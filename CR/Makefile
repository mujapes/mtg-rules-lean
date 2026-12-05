# Incremental, parallel check of the CR files: `make -j4` (only changed files and
# their dependents are rechecked; each file produces a .olean stamp).
B ?= $(HOME)/dl/lean/lean-4.36.0-linux_aarch64
export LEAN_PATH := $(B)/lib/lean:$(abspath ..)
SRC := $(wildcard *.lean)
all: $(SRC:.lean=.olean)
%.olean: %.lean
	@nice $(B)/bin/lean -o $@ $< > $*.log 2>&1 && echo "ok   $<" || { echo "FAIL $<"; grep -m3 error $*.log; rm -f $@; exit 1; }
# dependencies (from import lines; full list generated in prof/deps.mk)
-include prof/deps.mk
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

# one-process check of every file (prelude loaded once): `make one`  (~20 s vs ~96 s file by file)
ORDER := Zones Window Events Layers Depend Priority Triggers Replace Resolve Turn Combat Casting Cleanup Loops Declare Attack Block Strike SBA Untap Game GameTrig GameWin GamePrio GamePass GameCast GameSpell GameEff GameTarget GameCombat GameCombatStep GameLayers GameReplace GameTurn GameTurnMask GameTurnLoop GameFlow GameAttack GameBlock GameDamage GameStrike GameOrder GameLand Evasion GameEvasion GameProtect GameKw GameMove GameCards GameCounter GameMoveR GameToken GameTap Commander Leave GameCastEv GameDuration GameFlashback CastFrom GameActivate GameEquip GameStatic GameCopy CastKw GameCosts GameInfo ExtraTurn GameAura
one:
	@mkdir -p all; echo 'noncomputable section' > all/All.lean; for m in $(ORDER); do grep -v '^import ' $$m.lean >> all/All.lean; echo >> all/All.lean; done; echo end >> all/All.lean
	@nice $(B)/bin/lean all/All.lean > all/All.log 2>&1 && echo "ok   all ($(words $(ORDER)) files)" || { echo FAIL; grep -m5 error all/All.log; exit 1; }
.PHONY: one

# per-declaration cost watch: lists every proof/def taking > 0.5 s in the combined check
slow:
	@mkdir -p all; ( echo 'set_option trace.profiler true'; echo 'set_option trace.profiler.threshold 500'; cat all/All.lean ) > all/Slow.lean
	@nice $(B)/bin/lean all/Slow.lean 2>&1 | grep -E '^\[Elab\.(async|command)\]' | sed -E 's/✅️ //; s/elaborating proof of //' | cut -c1-110 | sort -t[ -k3 -rn | head -25
.PHONY: slow
GameSpell.olean: GameCast.olean
GameEff.olean: GameSpell.olean
GameTarget.olean: GameEff.olean
GameCombat.olean: GameTarget.olean
GameCombatStep.olean: GameCombat.olean Strike.olean
GameLayers.olean: GameCombatStep.olean Layers.olean
GameReplace.olean: GameLayers.olean Replace.olean
GameTurn.olean: Game.olean Turn.olean
GameTurnLoop.olean: GameTurn.olean
GameFlow.olean: GameTurnLoop.olean GamePass.olean
GameAttack.olean: GameFlow.olean Declare.olean
GameBlock.olean: GameAttack.olean
GameDamage.olean: GameBlock.olean GameCombatStep.olean
GameDamage.olean: Combat.olean
GameStrike.olean: GameDamage.olean Strike.olean
GameOrder.olean: GameWin.olean
CastFrom.olean: GameFlashback.olean
GameAbil.olean: GameInfo.olean GameLayers.olean
GameInfo.olean: GameCosts.olean
