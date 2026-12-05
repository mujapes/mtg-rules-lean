# Incremental, parallel check of the CR files: `make -j4` (only changed files and
# their dependents are rechecked; each file produces a .olean stamp).
B ?= $(HOME)/dl/lean/lean-4.36.0-linux_aarch64
export LEAN_PATH := $(B)/lib/lean:$(abspath ..)
SRC := $(wildcard *.lean)
all: $(SRC:.lean=.olean)
%.olean: %.lean
	@nice $(B)/bin/lean -o $@ $< > $*.log 2>&1 && echo "ok   $<" || { echo "FAIL $<"; grep -m3 error $*.log; rm -f $@; exit 1; }
# dependencies (from import lines)
Events.olean Triggers.olean: Zones.olean
Triggers.olean SBA.olean: Window.olean
Depend.olean: Layers.olean
Block.olean: Declare.olean
clean:
	rm -f *.olean *.ilean *.log
.PHONY: all clean
Game.olean: SBA.olean Zones.olean
SBA.olean: Window.olean
Game.olean: Events.olean
GameTrig.olean: Game.olean
GameWin.olean: GameTrig.olean Window.olean
GamePrio.olean: GameWin.olean
GamePass.olean: GamePrio.olean Priority.olean
GameCast.olean: GamePass.olean Casting.olean
