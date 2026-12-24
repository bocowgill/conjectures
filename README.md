# Conjectures

This is a home for organizing work on interesting mathematical conjectures
formalized in Lean, in the spirit of
[FormalConjectures](https://github.com/google-deepmind/formal-conjectures).

Someday, we plan to submit these conjectures to FormalConjectures.

## Set up on a new computer

[Install Lean 4 with elan](https://lean-lang.org/install/), then run:

```sh
git clone https://github.com/bocowgill/conjectures.git
cd conjectures
lake exe cache get
lake build
```

Open the repository root in your Lean editor. The checked-in `lean-toolchain` and
`lake-manifest.json` pin Lean and Mathlib to the versions used by the pinned
FormalConjectures commit in `lakefile.toml`.

## Work on a conjecture

Copy the [conjecture template](templates/Conjecture.lean) into `Conjectures/`.

```sh
cp templates/Conjecture.lean Conjectures/MyConjecture.lean
```

Fill in the year, problem title, source citation, namespace, theorem name, and
docstring. Replace `Statement` with the Lean proposition and `AMS 11` with the
appropriate AMS codes in ascending order. Keep `by sorry` for an open statement.

Check the draft with `lake build Conjectures.MyConjecture`.

Pull before starting on another computer. Commit and push your branch before
switching computers.

## Submit to FormalConjectures

Start a branch from the current upstream `main` in a FormalConjectures checkout.
Copy the finished statement into the appropriate `FormalConjectures/<Source>/`
directory. Check its source and tags, then build the changed module there with
`lake --wfail build` followed by the module name. Push the branch to your fork
and open an upstream pull request. Follow the
[FormalConjectures contribution guide](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md).

## License

[Apache License 2.0](LICENSE)
