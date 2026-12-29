param(
  [string] $LeanBin,
  [string] $Mathlib = (Join-Path $PSScriptRoot '.lake\packages\mathlib'),
  [string] $Packages = (Join-Path $PSScriptRoot '.lake\packages')
)
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
  $exe = if ($LeanBin) {
    (Resolve-Path -LiteralPath (Join-Path $LeanBin 'lean.exe')).Path
  } else {
    (Get-Command lean.exe -CommandType Application -ErrorAction Stop).Source
  }
  & python -X utf8 -u 'audit/verify.py' --lean $exe --mathlib $Mathlib --packages $Packages
  if ($LASTEXITCODE -ne 0) { throw 'Lean verification failed' }
} finally {
  Pop-Location
}
