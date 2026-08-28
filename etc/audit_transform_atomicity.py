#!/usr/bin/env python3
"""Source gate for the two GTIRB mutation transactions in Disassembler.cpp.

This is intentionally a lexical source audit, not a runtime test.  It rejects
fallible operations after the first mutation boundary and rejects semantic
one-record-at-a-time throws in the exact-target preflight.  Comments and
string/character literals are masked before locating functions, markers, and
tokens, so examples in diagnostics cannot accidentally satisfy the gate.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import sys


PCREL_FUNCTION = "recoverAnalyzerX64PcRelativeOperands"
EXACT_FUNCTION = "materializeExactPeSymbolicTargets"
PCREL_COMMIT_MARKER = "size_t CommittedGeometryPlans = 0;"
EXACT_COMMIT_NAME = "CommitExactTargetBatch"


@dataclass(frozen=True)
class Finding:
    rule: str
    function: str
    line: int
    token: str
    statement: str


def mask_cpp(source: str) -> str:
    """Mask comments and literals while preserving offsets and newlines."""

    result = list(source)
    size = len(source)
    index = 0

    def blank(begin: int, end: int) -> None:
        for position in range(begin, end):
            if result[position] != "\n":
                result[position] = " "

    while index < size:
        if source.startswith("//", index):
            end = source.find("\n", index + 2)
            end = size if end < 0 else end
            blank(index, end)
            index = end
            continue
        if source.startswith("/*", index):
            end = source.find("*/", index + 2)
            end = size if end < 0 else end + 2
            blank(index, end)
            index = end
            continue

        # C++ raw string: R"delimiter(contents)delimiter".  Prefixes such as
        # u8R are harmless because locating the R is sufficient.
        if source.startswith('R"', index):
            delimiter_end = source.find("(", index + 2)
            if delimiter_end >= 0:
                delimiter = source[index + 2 : delimiter_end]
                terminator = ")" + delimiter + '"'
                end = source.find(terminator, delimiter_end + 1)
                end = size if end < 0 else end + len(terminator)
                blank(index, end)
                index = end
                continue

        if source[index] in ('"', "'"):
            quote = source[index]
            begin = index
            index += 1
            while index < size:
                if source[index] == "\\":
                    index = min(size, index + 2)
                elif source[index] == quote:
                    index += 1
                    break
                else:
                    index += 1
            blank(begin, index)
            continue
        index += 1
    return "".join(result)


def line_number(source: str, offset: int) -> int:
    return source.count("\n", 0, offset) + 1


def matching_brace(masked: str, opening: int) -> int:
    depth = 0
    for position in range(opening, len(masked)):
        if masked[position] == "{":
            depth += 1
        elif masked[position] == "}":
            depth -= 1
            if depth == 0:
                return position
    raise ValueError("unmatched opening brace")


def matching_delimiter(masked: str, opening: int, left: str, right: str) -> int:
    depth = 0
    for position in range(opening, len(masked)):
        if masked[position] == left:
            depth += 1
        elif masked[position] == right:
            depth -= 1
            if depth == 0:
                return position
    raise ValueError(f"unmatched {left!r} delimiter")


def function_bounds(masked: str, name: str) -> tuple[int, int]:
    matches = list(re.finditer(r"\bvoid\s+" + re.escape(name) + r"\s*\(", masked))
    if len(matches) != 1:
        raise ValueError(f"expected one definition of {name}, found {len(matches)}")
    opening = masked.find("{", matches[0].end())
    if opening < 0:
        raise ValueError(f"missing body for {name}")
    return opening, matching_brace(masked, opening)


def unique_literal(masked: str, literal: str, begin: int, end: int) -> int:
    positions: list[int] = []
    cursor = begin
    while True:
        cursor = masked.find(literal, cursor, end)
        if cursor < 0:
            break
        positions.append(cursor)
        cursor += len(literal)
    if len(positions) != 1:
        raise ValueError(f"expected one real marker {literal!r}, found {len(positions)}")
    return positions[0]


def statement_at(source: str, offset: int, limit: int) -> str:
    begin = source.rfind("\n", 0, offset) + 1
    end = source.find(";", offset, limit)
    if end < 0:
        end = source.find("\n", offset, limit)
    if end < 0:
        end = min(limit, offset + 240)
    return " ".join(source[begin : end + 1].split())


FALLIBLE_PATTERNS = (
    ("throw", re.compile(r"\bthrow\b")),
    ("at", re.compile(r"\.at\s*\(")),
    (
        "file_io",
        re.compile(
            r"\bstd::(?:i|o|)fstream\b|\b(?:fopen|freopen|CreateFile[AW]?)\s*\("
        ),
    ),
)


def fallible_findings(
    source: str,
    masked: str,
    function: str,
    begin: int,
    end: int,
    rule_prefix: str,
    allowed_tokens: set[str] | None = None,
) -> list[Finding]:
    allowed = allowed_tokens or set()
    findings: list[Finding] = []
    for token, pattern in FALLIBLE_PATTERNS:
        if token in allowed:
            continue
        for match in pattern.finditer(masked, begin, end):
            findings.append(
                Finding(
                    f"{rule_prefix}_{token.upper()}",
                    function,
                    line_number(source, match.start()),
                    token,
                    statement_at(source, match.start(), end),
                )
            )
    return findings


# These are input-dependent semantic failures.  They must be accumulated in a
# ledger/taxonomy before mutation instead of aborting at the first record.
SEMANTIC_THROW = re.compile(
    r"(?:ambiguous|conflict|duplicate|overlapping|overflow|lacks exact|"
    r"fallback symbol anchor changes|anchor binding count mismatch|"
    r"embedded-RVA preflight requires)",
    re.IGNORECASE,
)


def semantic_direct_throws(
    source: str, masked: str, begin: int, end: int
) -> list[Finding]:
    findings: list[Finding] = []
    throw_pattern = re.compile(r"\bthrow\b")
    for match in throw_pattern.finditer(masked, begin, end):
        statement = statement_at(source, match.start(), end)
        if SEMANTIC_THROW.search(statement):
            findings.append(
                Finding(
                    "EXACT_SEMANTIC_DIRECT_THROW",
                    EXACT_FUNCTION,
                    line_number(source, match.start()),
                    "throw",
                    statement,
                )
            )
    return findings


EXACT_MUTATION = re.compile(
    r"(?:"
    r"Block(?:Encodings|Alignments)\s*->\s*erase\s*\(|"
    r"\bInterval\s*->\s*(?:removeBlock|addBlock)\s*(?:<[^;{}]*>)?\s*\(|"
    r"->\s*set(?:Size|Referent|Address|AtEnd)\s*\(|"
    r"\(\*Block(?:Encodings|Alignments)\)\s*\[|"
    r"\b(?:CodeSplits|AnalyzerOwnedBlocks)\s*\.\s*emplace_back\s*\("
    r")"
)


def audit_source(source: str) -> list[Finding]:
    masked = mask_cpp(source)
    findings: list[Finding] = []

    try:
        pcrel_begin, pcrel_end = function_bounds(masked, PCREL_FUNCTION)
        pcrel_publish_pattern = re.compile(
            r"\bauto\s+(?:PublishPreparedPcRelativeTransaction|"
            r"PublishPcRelativeRecipe)\s*=\s*"
            r"\[[^\]]*\]\s*\([^)]*\)\s*\{"
        )
        pcrel_publishers = list(
            pcrel_publish_pattern.finditer(masked, pcrel_begin, pcrel_end)
        )
        if len(pcrel_publishers) > 1:
            raise ValueError(
                f"expected at most one prepared PCREL publisher, found {len(pcrel_publishers)}"
            )
        pcrel_publish_open = pcrel_publish_end = -1
        if pcrel_publishers:
            pcrel_publish_open = masked.rfind(
                "{", pcrel_publishers[0].start(), pcrel_publishers[0].end()
            )
            pcrel_publish_end = matching_brace(masked, pcrel_publish_open)
            pcrel_commit = pcrel_publish_open
            pcrel_commit_end = pcrel_publish_end
        else:
            pcrel_commit = unique_literal(
                masked, PCREL_COMMIT_MARKER, pcrel_begin, pcrel_end
            )
            pcrel_commit_end = pcrel_end
    except ValueError as error:
        findings.append(Finding("PCREL_MARKER", PCREL_FUNCTION, 0, "marker", str(error)))
    else:
        prepared_calls = len(
            list(
                re.finditer(
                    r"\bprepareMutationPlan\s*\(",
                    masked[pcrel_begin:pcrel_end],
                )
            )
        )
        publish_calls = len(
            list(
                re.finditer(
                    r"\bpublishMutationPlan\s*\(",
                    masked[pcrel_begin:pcrel_end],
                )
            )
        )
        if prepared_calls != 1 or publish_calls != 1:
            findings.append(
                Finding(
                    "PCREL_PLAN_NOT_EXECUTED",
                    PCREL_FUNCTION,
                    0,
                    "executor",
                    "one unified PCREL plan must be consumed by a production "
                    "prepare/publish pair; "
                    f"prepare={prepared_calls} publish={publish_calls}",
                )
            )
        forbidden_function_publish = re.compile(
            r"\b(?:PlannedFunctionOwner|FunctionDisposition|NameSymbolId|"
            r"NameSymbolPrepared|FunctionCanBeCreated)\b|"
            r"\bPcRelativeMutationPlan\s*\.\s*Functions\b|"
            r"\bAuxDataKind::(?:FunctionBlocks|FunctionEntries|FunctionNames)\b"
        )
        for match in forbidden_function_publish.finditer(
            masked, pcrel_begin, pcrel_end
        ):
            findings.append(
                Finding(
                    "PCREL_FUNCTION_PUBLICATION_FORBIDDEN",
                    PCREL_FUNCTION,
                    line_number(source, match.start()),
                    "function",
                    statement_at(source, match.start(), pcrel_end),
                )
            )
        pcrel_body = masked[pcrel_begin:pcrel_end]
        if not re.search(r"\b(?:PcRelativeMutationPlan\s*\.\s*)?OwnerHandoffs\b", pcrel_body):
            findings.append(
                Finding(
                    "PCREL_OWNER_HANDOFF_PLAN_MISSING",
                    PCREL_FUNCTION,
                    0,
                    "owner",
                    "PCREL plan must contain OwnerHandoff recipes only",
                )
            )
        if not re.search(
            r"\bAnalyzerOwnedBlocks\s*\.\s*emplace_back\s*\(", pcrel_body
        ):
            findings.append(
                Finding(
                    "PCREL_OWNER_HANDOFF_PUBLISH_MISSING",
                    PCREL_FUNCTION,
                    0,
                    "owner",
                    "OwnerHandoff publish must append final block/owner",
                )
            )
        if not re.search(
            r"PcRelativeExecution\s*\.\s*Published.*?"
            r"PcRelativeExecution\s*\.\s*PublishedOps.*?"
            r"MutationRecipes",
            masked[pcrel_begin:pcrel_end],
            re.DOTALL,
        ):
            findings.append(
                Finding(
                    "PCREL_EXECUTION_RESULT_UNCHECKED",
                    PCREL_FUNCTION,
                    0,
                    "result",
                    "publish result and exact recipe count must be checked before success",
                )
            )
        self_derived_fingerprint = re.compile(
            r"\bSourceFingerprint\s*=\s*[^;\n]*mutationPlanFingerprint\s*\("
        )
        for match in self_derived_fingerprint.finditer(
            masked, pcrel_begin, pcrel_end
        ):
            findings.append(
                Finding(
                    "PCREL_SOURCE_FINGERPRINT_SELF_DERIVED",
                    PCREL_FUNCTION,
                    line_number(source, match.start()),
                    "fingerprint",
                    statement_at(source, match.start(), pcrel_end),
                )
            )
        noop_prepare = re.compile(
            r"\[\s*\]\s*\([^{}]*\)\s*\{\s*return\s+true\s*;\s*\}"
        )
        prepare_call_pattern = re.compile(r"\bprepareMutationPlan\s*\(")
        for prepare_call in prepare_call_pattern.finditer(
            masked, pcrel_begin, pcrel_end
        ):
            opening = masked.find("(", prepare_call.start(), prepare_call.end())
            closing = matching_delimiter(masked, opening, "(", ")")
            if noop_prepare.search(masked, opening, closing):
                findings.append(
                    Finding(
                        "PCREL_PREPARE_NOOP_CALLBACK",
                        PCREL_FUNCTION,
                        line_number(source, prepare_call.start()),
                        "prepare",
                        "production prepare callback must resolve/fault-inject recipes, not return true unconditionally",
                    )
                )
        findings.extend(
            fallible_findings(
                source,
                masked,
                PCREL_FUNCTION,
                pcrel_commit,
                pcrel_commit_end,
                "PCREL_POST_COMMIT",
            )
        )
        pcrel_search = re.compile(
            r"\b(?:EnsureCodeBlock|ResolveTarget|CreateExactJumpTarget|"
            r"findFirstSymbol|findSymbol)\s*\(|"
            r"\.\s*find\s*\(|\bReader\s*\.\s*read\s*\(|"
            r"\bgtirb::Node::getByUUID\s*\("
        )
        for match in pcrel_search.finditer(
            masked, pcrel_commit, pcrel_commit_end
        ):
            findings.append(
                Finding(
                    "PCREL_PREPARED_COMMIT_SEARCH",
                    PCREL_FUNCTION,
                    line_number(source, match.start()),
                    "mutation",
                    statement_at(source, match.start(), pcrel_end),
                )
            )
        pcrel_failure_branch = re.compile(
            r"\breturn\s+(?:false|nullptr)\s*;|"
            r"\bFailPcRelative\s*\(|\b\w*Failure\w*\s*\+\+"
        )
        for match in pcrel_failure_branch.finditer(
            masked, pcrel_commit, pcrel_commit_end
        ):
            findings.append(
                Finding(
                    "PCREL_PREPARED_COMMIT_FAILURE_BRANCH",
                    PCREL_FUNCTION,
                    line_number(source, match.start()),
                    "failure",
                    statement_at(source, match.start(), pcrel_end),
                )
            )

    try:
        exact_begin, exact_end = function_bounds(masked, EXACT_FUNCTION)
        lambda_pattern = re.compile(
            r"\bauto\s+"
            + re.escape(EXACT_COMMIT_NAME)
            + r"\s*=\s*\[[^\]]*\]\s*\{"
        )
        lambda_matches = list(
            lambda_pattern.finditer(masked, exact_begin, exact_end)
        )
        if len(lambda_matches) > 1:
            raise ValueError(
                f"expected at most one {EXACT_COMMIT_NAME} lambda, found {len(lambda_matches)}"
            )
        lambda_open = lambda_end = -1
        if lambda_matches:
            lambda_open = masked.rfind(
                "{", lambda_matches[0].start(), lambda_matches[0].end()
            )
            lambda_end = matching_brace(masked, lambda_open)

        call_pattern = re.compile(
            r"\b" + re.escape(EXACT_COMMIT_NAME) + r"\s*\(\s*\)\s*;"
        )
        call_matches = list(
            call_pattern.finditer(
                masked, lambda_end if lambda_end >= 0 else exact_begin, exact_end
            )
        )

        executor_pattern = re.compile(
            r"\b(?:executeAtomicPlan|executeImmutableMutationPlan)\s*\("
        )
        executor_matches = list(
            executor_pattern.finditer(masked, exact_begin, exact_end)
        )
        consumed_executors: list[tuple[re.Match[str], int]] = []
        for executor in executor_matches:
            opening = masked.find("(", executor.start(), executor.end())
            closing = matching_delimiter(masked, opening, "(", ")")
            if re.search(r"\bAtomicMutationPlan\b", masked[opening:closing]):
                consumed_executors.append((executor, closing))

        mutations = (
            list(EXACT_MUTATION.finditer(masked, lambda_open, lambda_end))
            if lambda_open >= 0
            else []
        )
    except ValueError as error:
        findings.append(Finding("EXACT_MARKER", EXACT_FUNCTION, 0, "marker", str(error)))
    else:
        aggregate_definitions = list(
            re.finditer(
                r"\bauto\s+AddExactTargetPreflightFailure\s*=",
                masked[exact_begin:exact_end],
            )
        )
        aggregate_calls = list(
            re.finditer(
                r"\bAddExactTargetPreflightFailure\s*\(",
                masked[exact_begin:exact_end],
            )
        )
        if len(aggregate_definitions) != 1 or len(aggregate_calls) < 2:
            findings.append(
                Finding(
                    "EXACT_AGGREGATE_TAXONOMY",
                    EXACT_FUNCTION,
                    0,
                    "aggregate",
                    "expected one in-function AddExactTargetPreflightFailure "
                    f"definition and multiple calls; definitions={len(aggregate_definitions)} "
                    f"calls={len(aggregate_calls)}",
                )
            )
        finalized_pattern = re.compile(r"\bfinalizeExactTargetPlan\s*\(")
        finalized_calls = list(
            finalized_pattern.finditer(masked, exact_begin, exact_end)
        )
        prepared_direct_pattern = re.compile(
            r"\bCommitPreparedExactTargetTransaction\s*\(\s*\)\s*;"
        )
        prepared_direct_calls = list(
            prepared_direct_pattern.finditer(masked, exact_begin, exact_end)
        )
        concrete_finalized_publish = (
            len(finalized_calls) == 1 and len(prepared_direct_calls) == 1
        )
        if len(consumed_executors) != 1 and not concrete_finalized_publish:
            findings.append(
                Finding(
                    "EXACT_PLAN_NOT_EXECUTED",
                    EXACT_FUNCTION,
                    0,
                    "executor",
                    "ImmutableMutationPlan must be consumed exactly once by the "
                    "production executor; "
                    f"consumers={len(consumed_executors)}",
                )
            )
        if len(finalized_calls) != 1:
            findings.append(
                Finding(
                    "EXACT_FINALIZED_PLAN_MISSING",
                    EXACT_FUNCTION,
                    0,
                    "finalize",
                    f"expected one finalizeExactTargetPlan call, found {len(finalized_calls)}",
                )
            )
        finalization_counts = (
            "PlannedFunctions",
            "PlannedSymbols",
            "PlannedExpressions",
            "PlannedMarkers",
        )
        missing_count_gates = [
            name
            for name in finalization_counts
            if not re.search(
                r"\bGeometryPlan\s*\.\s*Finalization\s*\.\s*"
                + re.escape(name)
                + r"\b",
                masked[exact_begin:exact_end],
            )
        ]
        if missing_count_gates:
            findings.append(
                Finding(
                    "EXACT_FINALIZED_PLAN_COUNT_GATE",
                    EXACT_FUNCTION,
                    0,
                    "counts",
                    "missing finalized-plan publish count gates: "
                    + ",".join(missing_count_gates),
                )
            )
        prepared_expression = re.search(
            r"\bstruct\s+PreparedPendingExpression\s*\{(?P<body>.*?)\};",
            masked[exact_begin:exact_end],
            re.DOTALL,
        )
        if not prepared_expression or not re.search(
            r"\bPlanId\b", prepared_expression.group("body")
        ):
            findings.append(
                Finding(
                    "EXACT_EXPRESSION_PLAN_ID_MAPPING",
                    EXACT_FUNCTION,
                    0,
                    "mapping",
                    "prepared expressions/embedded recipes require finalized PlanId mapping",
                )
            )
        marker_mapping = re.search(
            r"\bPrepared\w*Marker\w*\b.*\bPlanId\b|"
            r"\bMarker\w*ByPlanId\b|\bPlanId\w*Marker\b",
            masked[exact_begin:exact_end],
            re.DOTALL,
        )
        if not marker_mapping:
            findings.append(
                Finding(
                    "EXACT_MARKER_PLAN_ID_MAPPING",
                    EXACT_FUNCTION,
                    0,
                    "mapping",
                    "prepared marker recipes require finalized PlanId mapping",
                )
            )
        executor_mutation = re.compile(
            r"\b(?:PublishExactTargetGeometry|ExactSymbol)\s*\(|"
            r"\b(?:removeSymbolicExpression|addSymbolicExpression)\s*(?:<[^;{}]*>)?\s*\("
        )
        for executor, closing in consumed_executors:
            for mutation in executor_mutation.finditer(
                masked, executor.start(), closing
            ):
                findings.append(
                    Finding(
                        "EXACT_EXECUTOR_CAPTURED_MUTATION",
                        EXACT_FUNCTION,
                        line_number(source, mutation.start()),
                        "mutation",
                        statement_at(source, mutation.start(), closing),
                    )
                )
        precommit_end = min(
            [match.start() for match, _ in consumed_executors] or [exact_end]
        )
        prepared_commit_pattern = re.compile(
            r"\bauto\s+CommitPreparedExactTargetTransaction\s*=\s*"
            r"\[[^\]]*\]\s*\([^)]*\)\s*noexcept\s*\{"
        )
        prepared_commits = list(
            prepared_commit_pattern.finditer(masked, exact_begin, exact_end)
        )
        geometry_publish_pattern = re.compile(
            r"\bauto\s+PublishExactTargetGeometry\s*=\s*"
            r"\[[^\]]*\]\s*(?:\([^)]*\))?\s*(noexcept)?\s*\{"
        )
        geometry_publishers = list(
            geometry_publish_pattern.finditer(masked, exact_begin, exact_end)
        )
        if len(geometry_publishers) != 1:
            findings.append(
                Finding(
                    "EXACT_GEOMETRY_PUBLISH_MARKER",
                    EXACT_FUNCTION,
                    0,
                    "marker",
                    f"expected one exact geometry publisher, found {len(geometry_publishers)}",
                )
            )
        else:
            publisher = geometry_publishers[0]
            publisher_open = masked.rfind(
                "{", publisher.start(), publisher.end()
            )
            publisher_end = matching_brace(masked, publisher_open)
            if publisher.group(1) is None:
                findings.append(
                    Finding(
                        "EXACT_GEOMETRY_PUBLISH_NOT_NOEXCEPT",
                        EXACT_FUNCTION,
                        line_number(source, publisher.start()),
                        "noexcept",
                        "exact geometry publisher must be declared noexcept",
                    )
                )
            findings.extend(
                fallible_findings(
                    source,
                    masked,
                    EXACT_FUNCTION,
                    publisher_open,
                    publisher_end,
                    "EXACT_GEOMETRY_PUBLISH",
                )
            )
            publish_search = re.compile(
                r"\.\s*find\s*\(|\b(?:findFirstSymbol|findSymbol|ResolveTarget|EnsureTargetBlock)\s*\("
            )
            for search in publish_search.finditer(
                masked, publisher_open, publisher_end
            ):
                findings.append(
                    Finding(
                        "EXACT_GEOMETRY_PUBLISH_SEARCH",
                        EXACT_FUNCTION,
                        line_number(source, search.start()),
                        "search",
                        statement_at(source, search.start(), publisher_end),
                    )
                )
        if len(prepared_commits) == 1:
            prepared_open = masked.rfind(
                "{", prepared_commits[0].start(), prepared_commits[0].end()
            )
            prepared_end = matching_brace(masked, prepared_open)
            findings.extend(
                fallible_findings(
                    source,
                    masked,
                    EXACT_FUNCTION,
                    prepared_open,
                    prepared_end,
                    "EXACT_PREPARED_COMMIT",
                )
            )
            semantic_search = re.compile(
                r"\b(?:findFirstSymbol|ExactSymbol|ResolveTarget|EnsureTargetBlock)\s*\(|"
                r"\.\s*find\s*\("
            )
            for search in semantic_search.finditer(
                masked, prepared_open, prepared_end
            ):
                findings.append(
                    Finding(
                        "EXACT_PREPARED_COMMIT_SEARCH",
                        EXACT_FUNCTION,
                        line_number(source, search.start()),
                        "search",
                        statement_at(source, search.start(), prepared_end),
                    )
                )
            failure_branch = re.compile(
                r"\breturn\s+(?:false|nullptr)\s*;|"
                r"\b(?:Failure|Failures)\s*=|"
                r"\b\w*Failure\w*\s*\+\+"
            )
            for failure in failure_branch.finditer(
                masked, prepared_open, prepared_end
            ):
                findings.append(
                    Finding(
                        "EXACT_PREPARED_COMMIT_FAILURE_BRANCH",
                        EXACT_FUNCTION,
                        line_number(source, failure.start()),
                        "failure",
                        statement_at(source, failure.start(), prepared_end),
                    )
                )
        elif prepared_commits:
            findings.append(
                Finding(
                    "EXACT_PREPARED_COMMIT_MARKER",
                    EXACT_FUNCTION,
                    0,
                    "marker",
                    f"expected at most one prepared commit, found {len(prepared_commits)}",
                )
            )
        else:
            findings.append(
                Finding(
                    "EXACT_PREPARED_COMMIT_MARKER",
                    EXACT_FUNCTION,
                    0,
                    "marker",
                    "missing one noexcept prepared exact-target commit",
                )
            )

        failure_only_logged = re.compile(
            r"if\s*\(\s*!\s*\w+\s*\.\s*Committed\s*\)\s*"
            r"(?:\{\s*)?std::cerr"
        )
        for failure in failure_only_logged.finditer(
            masked, precommit_end, exact_end
        ):
            findings.append(
                Finding(
                    "EXACT_EXECUTION_FAILURE_ONLY_LOGGED",
                    EXACT_FUNCTION,
                    line_number(source, failure.start()),
                    "result",
                    statement_at(source, failure.start(), exact_end),
                )
            )
        for executor, closing in consumed_executors:
            if not re.search(
                r"\.\s*(?:Committed|Failures)\b", masked[closing:exact_end]
            ):
                findings.append(
                    Finding(
                        "EXACT_EXECUTION_RESULT_IGNORED",
                        EXACT_FUNCTION,
                        line_number(source, executor.start()),
                        "result",
                        "production must check executor Committed/Failures before success",
                    )
                )
        for direct_call in call_matches:
            findings.append(
                Finding(
                    "EXACT_ADHOC_COMMIT_PATH",
                    EXACT_FUNCTION,
                    line_number(source, direct_call.start()),
                    "commit",
                    statement_at(source, direct_call.start(), exact_end),
                )
            )

        commit_points = [match.start() for match in call_matches]
        commit_points.extend(match.start() for match, _ in consumed_executors)
        semantic_end = min(commit_points) if commit_points else exact_end
        findings.extend(
            semantic_direct_throws(source, masked, exact_begin, semantic_end)
        )
        if mutations:
            findings.extend(
                fallible_findings(
                    source,
                    masked,
                    EXACT_FUNCTION,
                    mutations[0].start(),
                    lambda_end,
                    "EXACT_COMMIT_POST_MUTATION",
                )
            )

        post_commit_begin = exact_end
        if call_matches:
            post_commit_begin = min(post_commit_begin, call_matches[0].end())
        if consumed_executors:
            post_commit_begin = min(post_commit_begin, consumed_executors[0][1] + 1)
        if post_commit_begin < exact_end:
            findings.extend(
                fallible_findings(
                    source,
                    masked,
                    EXACT_FUNCTION,
                    post_commit_begin,
                    exact_end,
                    "EXACT_POST_COMMIT_CALL",
                )
            )
            post_patterns = (
                (
                    "EXACT_POST_COMMIT_SYMBOL_RESOLUTION",
                    re.compile(r"\bExactSymbol\s*\("),
                ),
                (
                    "EXACT_POST_COMMIT_EXPRESSION_EDIT",
                    re.compile(
                        r"\b(?:removeSymbolicExpression|addSymbolicExpression)\s*(?:<[^;{}]*>)?\s*\("
                    ),
                ),
            )
            for rule, pattern in post_patterns:
                for match in pattern.finditer(masked, post_commit_begin, exact_end):
                    findings.append(
                        Finding(
                            rule,
                            EXACT_FUNCTION,
                            line_number(source, match.start()),
                            "mutation",
                            statement_at(source, match.start(), exact_end),
                        )
                    )
    symbol_definition = re.compile(
        r"\bgtirb::Symbol\s*\*\s*findFirstSymbol\s*\("
    )
    symbol_definitions = list(symbol_definition.finditer(masked))
    if len(symbol_definitions) != 1:
        findings.append(
            Finding(
                "SYMBOL_LOOKUP_DEFINITION",
                "findFirstSymbol",
                0,
                "definition",
                f"expected one findFirstSymbol definition, found {len(symbol_definitions)}",
            )
        )
    else:
        symbol_open = masked.find("{", symbol_definitions[0].end())
        symbol_end = matching_brace(masked, symbol_open)
        fatal_lookup = re.compile(r"\b(?:std::)?(?:exit|abort|terminate)\s*\(")
        for match in fatal_lookup.finditer(masked, symbol_open, symbol_end):
            findings.append(
                Finding(
                    "SYMBOL_LOOKUP_PROCESS_TERMINATION",
                    "findFirstSymbol",
                    line_number(source, match.start()),
                    "termination",
                    statement_at(source, match.start(), symbol_end),
                )
            )

    return sorted(findings, key=lambda item: (item.line, item.rule, item.token))


def self_test() -> None:
    fixture = r'''
gtirb::Symbol *findFirstSymbol() { return nullptr; }
void buildFunctions() {}
void recoverAnalyzerX64PcRelativeOperands() {
  // size_t CommittedGeometryPlans = 0;
  const char* fake = "size_t CommittedGeometryPlans = 0;";
  size_t CommittedGeometryPlans = 0;
  PcRelativeMutationPlan.OwnerHandoffs;
  AnalyzerOwnedBlocks.emplace_back(block, owner);
  size_t OwnerlessComponents = 0;
  values.at(2);
  std::ofstream pcrel_stream(path);
  EnsureCodeBlock();
  ResolveTarget();
  interval.addSymbolicExpression();
  throw one;
  throw two;
}
void materializeExactPeSymbolicTargets() {
  auto AddExactTargetPreflightFailure = [&](int failure) { consume(failure); };
  AddExactTargetPreflightFailure(1);
  AddExactTargetPreflightFailure(2);
  if (bad) throw std::runtime_error("ambiguous exact-target owner");
  auto PublishExactTargetGeometry = [&]() noexcept {};
  auto CommitExactTargetBatch = [&] {
    const char* fake = "BlockEncodings->erase(Node->getUUID());";
    BlockEncodings->erase(Node->getUUID());
    values.at(0);
    throw inside_commit;
  };
  auto CommitPreparedExactTargetTransaction = [&]() noexcept {};
  // CommitExactTargetBatch();
  CommitExactTargetBatch();
  ExactSymbol(target, base, addend);
  interval.removeSymbolicExpression(offset);
  values.at(1);
  std::ofstream stream(path);
  throw after_commit;
}
'''
    findings = audit_source(fixture)
    counts: dict[str, int] = {}
    for finding in findings:
        counts[finding.rule] = counts.get(finding.rule, 0) + 1
    expected = {
        "PCREL_EXECUTION_RESULT_UNCHECKED": 1,
        "PCREL_PLAN_NOT_EXECUTED": 1,
        "PCREL_POST_COMMIT_AT": 1,
        "PCREL_POST_COMMIT_FILE_IO": 1,
        "PCREL_POST_COMMIT_THROW": 2,
        "PCREL_PREPARED_COMMIT_SEARCH": 2,
        "EXACT_SEMANTIC_DIRECT_THROW": 1,
        "EXACT_COMMIT_POST_MUTATION_AT": 1,
        "EXACT_COMMIT_POST_MUTATION_THROW": 1,
        "EXACT_POST_COMMIT_CALL_AT": 1,
        "EXACT_POST_COMMIT_CALL_FILE_IO": 1,
        "EXACT_POST_COMMIT_CALL_THROW": 1,
        "EXACT_PLAN_NOT_EXECUTED": 1,
        "EXACT_FINALIZED_PLAN_MISSING": 1,
        "EXACT_FINALIZED_PLAN_COUNT_GATE": 1,
        "EXACT_EXPRESSION_PLAN_ID_MAPPING": 1,
        "EXACT_MARKER_PLAN_ID_MAPPING": 1,
        "EXACT_ADHOC_COMMIT_PATH": 1,
        "EXACT_POST_COMMIT_SYMBOL_RESOLUTION": 1,
        "EXACT_POST_COMMIT_EXPRESSION_EDIT": 1,
    }
    if counts != expected:
        raise AssertionError(f"multi-failure taxonomy mismatch: {counts} != {expected}")

    duplicate = fixture.replace(
        "size_t CommittedGeometryPlans = 0;\n  PcRelativeMutationPlan.OwnerHandoffs;",
        "size_t CommittedGeometryPlans = 0;\n"
        "  size_t CommittedGeometryPlans = 0;\n  PcRelativeMutationPlan.OwnerHandoffs;",
    )
    marker_findings = audit_source(duplicate)
    if sum(item.rule == "PCREL_MARKER" for item in marker_findings) != 1:
        raise AssertionError("duplicate real marker was not rejected")

    fake_executor = fixture.replace(
        "CommitExactTargetBatch();",
        "auto execution = executeAtomicPlan(state, AtomicMutationPlan, "
        "[&](auto&) { ExactSymbol(target, base, addend); return true; });",
    )
    executor_findings = audit_source(fake_executor)
    executor_rules = {item.rule for item in executor_findings}
    if "EXACT_EXECUTOR_CAPTURED_MUTATION" not in executor_rules:
        raise AssertionError("captured real-state mutation inside executor was not rejected")
    if "EXACT_EXECUTION_RESULT_IGNORED" not in executor_rules:
        raise AssertionError("ignored executor result was not rejected")
    print("PASS atomicity source-gate self-test: comments/literals masked, markers unique, failures=22")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--source",
        type=Path,
        default=Path(__file__).resolve().parents[1]
        / "src"
        / "passes"
        / "Disassembler.cpp",
    )
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return 0

    source = args.source.read_text(encoding="utf-8")
    findings = audit_source(source)
    if not findings:
        print("PASS transform atomicity source gate: 0 findings")
        return 0
    print("rule\tfunction\tline\ttoken\tstatement")
    for finding in findings:
        print(
            f"{finding.rule}\t{finding.function}\t{finding.line}\t"
            f"{finding.token}\t{finding.statement}"
        )
    print(f"FAIL transform atomicity source gate: findings={len(findings)}")
    return 2


if __name__ == "__main__":
    sys.exit(main())
