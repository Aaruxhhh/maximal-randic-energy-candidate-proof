# Check both RandicAnalytic.lean and RandicAnalyticExtended.lean
# against the local Lean 4.19.0 and Mathlib installation.
$ErrorActionPreference = 'Stop'
$root = Join-Path $env:LOCALAPPDATA 'WilsonLean419'
$lean = Join-Path $root 'lean-4.19.0-windows\bin\lean.exe'
$mathlib = Join-Path $root 'mathlib'
$oldPath = $env:LEAN_PATH
try {
    $libraries = @(Get-ChildItem (Join-Path $mathlib '.lake\packages') -Directory |
        ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' })
    $libraries += Join-Path $mathlib '.lake\build\lib\lean'
    $env:LEAN_PATH = $libraries -join ';'
    & $lean --version
    if ($LASTEXITCODE -ne 0) { throw 'Lean did not start.' }
    foreach ($name in @('RandicAnalytic.lean', 'RandicAnalyticExtended.lean')) {
        $source = Join-Path $PSScriptRoot $name
        Write-Output "Checking $name ..."
        & $lean -DwarningAsError=true $source
        if ($LASTEXITCODE -ne 0) { throw "Lean rejected $name." }
        $hash = (Get-FileHash -Algorithm SHA256 -LiteralPath $source).Hash
        Write-Output "ACCEPTED: $name (SHA-256: $hash)"
    }
    Write-Output 'Lean accepted both modules with zero warnings and zero sorry.'
} finally {
    $env:LEAN_PATH = $oldPath
}
