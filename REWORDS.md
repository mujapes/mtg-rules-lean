# Proposed rewordings that close each hole (numbers = HOLES.md)

220/228 | new general rule 603.2i: "Whenever an event occurs or a player gains or loses a designation, all continuous effects are reapplied before the game checks whether any trigger conditions have been met." Then delete 702.131d and 702.195c.
221 | 702.124e add: "If a condition refers to your commander while you have two commanders, it is true if it would be true for either of them."
222 | new 704.3a: "Some rules state that an action happens immediately and is not a state-based action (702.145c-g, 800.4c). Such actions are performed after each event and before state-based actions are checked, in APNAP order."
223 | 702.151b: "...causes the Equipment to stop being a creature. This is a type-changing effect from the reconfigure ability; its timestamp is the time the Equipment became attached."
224 | 702.165c: "For the purposes of backup, an object's copiable abilities are considered printed on it, in the order they appear in its copiable values."
226 | 113.8 add: "Some inherent abilities have no source (speed 702.179d, the monarch 726.2, the initiative 727.2, rad counters 729.1). Any rule or effect that checks the source of such an ability finds no source, and its condition is false." Remove the per-rule "exception to 113.8" notes.
227 | 702.179f: "...their speed is 0 for the purpose of an effect that refers to speed. Rules that check whether a player 'has no speed' are unaffected."

## Older holes (chapters 1-6)
1 | 613.8b: "If several dependencies form a loop, the effects in that loop are treated as a single group that depends on everything any member depends on; within the group, apply in timestamp order."
2 | 613.8 add: "Once an effect's set of affected objects is locked (613.6), dependency can change only the order of application, never that set."
57 | 506.4c: "...it remains an attacking creature but isn't attacking any player, planeswalker, or battle. It can be blocked by any creature controlled by the player or by a protector of the battle it was attacking when it was removed." (or: "...it can't be blocked" — pick one; both 506.4c and 509.1a then agree)
58 | 502.2: "If there was no previous turn, or the previous turn's active player has left the game, skip this check."
65 | 603.8: "The game checks state-triggered abilities only between instructions of a resolving spell or ability, never during a single instruction."
71 | 608.2c: replace "apply the rules of English" with "follow the Oracle text's templated meaning as defined by section 7 and the card's rulings; where those are silent, ..." — honestly unfixable fully; best: a published template glossary
73 | 609.5: "If an effect would need to break a tie and doesn't say how, the tied choices are all chosen" (or "none") — one default
78 | 613.7a add: "If two effects have the same timestamp, the one whose source text appears earlier on the object is applied first; an ability granted to an object is considered to follow its printed text."
81 | 614.12: "To determine which replacement effects apply as a permanent enters, consider it with only copy effects and the replacement effects already applied, iterated until no new ones apply."
85 | 700.1: "Each happening is a set of single events (one per object or player affected). An ability that refers to a single event sees the whole set as one event unless it refers to a specific object or player."
86 | 616.1: "If no affected object or player exists, the controller of the effect that generates the event is the affected player."
230 | 704.2: "State-based actions are checked throughout the game. Where a state-based action requires a choice, the player named in that rule makes it; if several players must choose during one check, they do so in APNAP order. Rule 704.6d is an option its owner may decline."
231 | 704.3 add: "Each state-based action removes an object, counter, player or designation-less state from the game, or gives a designation that it can't give again; therefore the check always ends." (proof obligation, see proofs/Sba.lean)
232 | 706.6: "...A roll that an instruction of the same ability tells the player to ignore is ignored as it is rolled: it never causes abilities to trigger and is never considered rolled."
233 | 707.9f: "...To determine whether such an exception applies, apply the copy effect with each earlier-written exception of that effect, but without this exception and any later ones."
234 | 708.12: "...it uses the characteristics of the card (or token) as printed or defined by its creator, ignoring all continuous effects, including copy effects."
236 | 713.8d: "...applying one of those replacement effects to one of the two cards affects both cards, even if that effect could apply to only one of them."  (or the opposite: "...applies only to the cards it can apply to; the cards then move separately")
237 | 723.3c: "...or phases in prepared, if no copy created this way for that permanent exists in exile, its controller creates a copy..."
240 | 712.7: "Only permanents represented by double-faced tokens and double-faced cards, and merged permanents with at least one such component (see 731.2i), can transform or convert."
241/242 | 733.1b: "A loop is a sequence of game actions after which the complete game state (including the order of hidden cards and all counts the game tracks) is the same as before it." 733.4: "If the game state repeats through a loop in which every action is mandatory, the game is a draw." Note: mandatory sequences that never repeat a state are still undecidable; the rules should accept this explicitly (e.g. a tournament step cap) rather than imply a draw is always detectable.

## Refinement status in the real game loop (proofs/CR/Refinement.lean)
Refinement = the loop's (perfected) behaviour equals the literal existing rule wherever the existing rule is defined.

| reword | implemented in loop | theorem | status |
|---|---|---|---|
| 57 (506.4c/509.1a) | blkDef (GameValidStack) | r57_blocker | proven |
| 2 (613.6 lock) | PTLock.ptK | r2_lock (single-layer abilities) | proven |
| 1 (613.8b loops) | PTDepend.ptD (timestamp order when no dependency; else scheduler incl. resolved effects by timestamp) | r1_general (P/T-blind abilities: ptD = ptK), r1_depend_static_free, regression R1Witness.r1_fixed | proven |
| 231 (704.3 terminates) | wsys window, measure μ | r231_window | proven |
| 78 (613.7a ties) | CEff.pos text position; before breaks ts ties by it (staticEffs, PTLock.lockedEffs) | r78_refines, r78_ties | proven |
| 58 (502.2 day/night) | FC.dn + FC.casts; dnTurn at each new turn (skip if previous active player left; never on turn 1) | r58_refines (= literal 502.2 on the history), r58_first, r58_left, r58_input_keeps, r58_step_keeps | proven |
| 86 (616.1 chooser) | RCtx.pick takes the chooser; damageStepR asks chooser g a (affected player, else source controller) | r86_refines (= literal 616.1 affected player), r86_fallback, r86_loop | proven |
| 220/228, 221-227, 65, 71, 73, 81, 85, 230, 232-237, 240, 241/242 | not in the loop | - | unproven |
