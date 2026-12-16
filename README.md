# dialogical

## Design Notes

- The rules follow section 5.1 of Rahman & Gallois (2024), "Dialogical Logic and Constructive Type Theory: New Explorations".
- Repetition ranks are fixed at O = 1 and P = 2, as the paper suggests (SR0). But the rank selection are not moves, so after move `0` our move numbers are `k - 2`.
- After move `0`, every single move challenges some earlier statement or defends against some earlier challenge.
- Every new statement is a proper sub-formula of the statement it reacts to. This ensures that the formula shrinks and in conjuction with repetition limits, ensures the play terminates.
- A player may challenge any earlier statement of the opponent, not only the latest one. NB: SR1i restricts only which challenge a player may defend against, not which statement may be challenged.
- SR1i: A player may defend only against the opponent's last open challenge and each challenge can be answered once.
- SR1c: A player may defend against any earlier challenge of the opponent, but limited by repetition rank.
