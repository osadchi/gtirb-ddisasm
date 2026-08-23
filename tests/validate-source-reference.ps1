[CmdletBinding()]
param(
    [Parameter(Mandatory = $true)]
    [ValidateSet('14aug26', '18aug26II')]
    [string]$Project,

    [Parameter(Mandatory = $true)]
    [string]$Reference
)

$ErrorActionPreference = 'Stop'
$manifestPath = Join-Path $PSScriptRoot 'source-reference-manifest.tsv'
$entries = Import-Csv -LiteralPath $manifestPath -Delimiter "`t"
$entry = $entries | Where-Object { $_.project -ceq $Project }
if ($null -eq $entry) {
    throw "No source reference is registered for project '$Project'."
}

$expectedPath = [System.IO.Path]::GetFullPath($entry.path)
$actualPath = [System.IO.Path]::GetFullPath(
    (Resolve-Path -LiteralPath $Reference).Path)
if (-not [System.StringComparer]::OrdinalIgnoreCase.Equals(
        $expectedPath, $actualPath)) {
    throw "Reference path rejected for ${Project}: '$actualPath'; expected immutable source '$expectedPath'."
}

$item = Get-Item -LiteralPath $actualPath
$expectedSize = [uint64]$entry.size
if ([uint64]$item.Length -ne $expectedSize) {
    throw "Reference size mismatch for ${Project}: $($item.Length); expected $expectedSize."
}

$actualHash = (Get-FileHash -Algorithm SHA256 -LiteralPath $actualPath).Hash
if (-not [System.StringComparer]::OrdinalIgnoreCase.Equals(
        $entry.sha256, $actualHash)) {
    throw "Reference SHA-256 mismatch for ${Project}: $actualHash; expected $($entry.sha256)."
}

[pscustomobject]@{
    Project = $Project
    Reference = $actualPath
    Size = [uint64]$item.Length
    SHA256 = $actualHash
}
