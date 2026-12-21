# Run the full Lean build. The launcher accepts --lean and --mathlib overrides.
$ErrorActionPreference = 'Stop'
& python -I (Join-Path $PSScriptRoot 'check.py') @args
if ($LASTEXITCODE -ne 0) { throw 'Lean verification failed.' }
