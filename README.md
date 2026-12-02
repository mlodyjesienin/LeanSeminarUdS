# LeanSeminarUdS

## How to run the project 

Assuming Git and Lean is already installed.

```sh
git clone https://github.com/mlodyjesienin/LeanSeminarUdS.git
cd LeanSeminarUdS
lake exe cache get
lake build
```

`lake exe cache get` downloads precompiled mathlib files to speed up the build.
`lake build` checks the project. The required Lean version is selected automatically
from `lean-toolchain`.
