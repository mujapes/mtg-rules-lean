import CR.SeatOKP1
import CR.SeatOKP2
import CR.SeatOKP3
/-!
# Every object's owner and controller is a real seat (108.3, 110.2)

`Seats n g`: every object in every zone has owner < n and controller < n. New owner/controller
values only enter through effects that name a player (701.7a token creation under a player,
gain control), so the effect language gets a side condition `EffI.seatOK n` (those players
are seats). Zone moves pick the object's own controller or owner (Game.zctl, holderOf),
SBA deaths and 800.4a hand control back to the owner, copies keep the original's: all
preserved without any hypothesis. Proven for every primitive, then the whole loop:
cplay (CMove), fcrun (the turn flow), grun and lrun (players leaving).
-/
-- CR.SeatOK is split into the parts above (kernel/notes/module-splits.md); every name is unchanged.
