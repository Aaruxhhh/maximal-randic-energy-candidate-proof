# Compile and run the exact-arithmetic checks.
# Requires only Windows .NET Framework csc.exe (no Python or third-party packages).
$ErrorActionPreference = 'Stop'
$src = Join-Path $PSScriptRoot 'VerifyRandic.cs'
$csv = Join-Path $PSScriptRoot '../certificates/cases.csv'
$csc = Join-Path $env:WINDIR 'Microsoft.NET\Framework64\v4.0.30319\csc.exe'
if (-not (Test-Path -LiteralPath $csc)) {
    throw "Could not find csc.exe at $csc"
}
$exe = Join-Path ([IO.Path]::GetTempPath()) ("VerifyRandic-" + [guid]::NewGuid().ToString("N") + ".exe")
try {
    & $csc /nologo /optimize+ /r:System.Numerics.dll /out:$exe $src
    if ($LASTEXITCODE -ne 0) {
        throw "Compilation failed."
    }
    & $exe $csv
    if ($LASTEXITCODE -ne 0) {
        throw "Verification failed."
    }
} finally {
    if (Test-Path -LiteralPath $exe) { Remove-Item -LiteralPath $exe -Force }
}
