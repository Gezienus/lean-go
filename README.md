# lean-go

`lean-go` is a proof of concept. It decides whether a move in a game of Go is winning, for
easy positions on very small boards, and proves its verdict in Lean. The verdict is stated in
terms of a short model of Go, [`LeanGo/Spec.lean`](LeanGo/Spec.lean), and the proof is checked
by Lean's kernel. Trusting a verdict therefore takes two things: agreeing that the model
describes Go, and trusting the kernel. The program itself need not be trusted.

Why this project exists: [WHY.md](WHY.md).

## Look at it

Step through the example games in your browser: <https://gezienus.github.io/lean-go/>

## Run it

Install [Lean](https://lean-lang.org), download this repository (green **Code** button →
**Download ZIP**), and run these commands in its folder:

```
lake build
lake exe gocert examples/game4x4.sgf --move 11
lake env lean out/game4x4_m11.lean
```

The second command decides move 11 of an example game and writes the proof; the third has
Lean's kernel check it. If the proof is correct, Lean reports no error and only prints the
axioms it uses: `[propext, Quot.sound]`.

To play moves yourself and see for each one whether it is winning, start the viewer (it needs
[Python 3](https://www.python.org); on Windows, type `python` instead of `python3`) and open
<http://127.0.0.1:8765/> in a browser:

```
python3 viewer/goviewer.py
```

## Limits

2×2 and 3×3 boards, and the later part of a 4×4 game. The proofs grow quickly towards the
start of the game.

More in [DETAILS.md](DETAILS.md): the rules, how it works, all options, and results.

## Credits

Herman Stel and Claude worked on this together: the idea, direction and decisions are
Herman's; most of the code and documentation was produced by Claude. Responsibility lies with
Herman Stel.

## License

Copyright 2026 Herman Stel. Released under the [Apache License 2.0](LICENSE).
