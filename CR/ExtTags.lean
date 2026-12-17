import CR.Madness
import CR.AfterPhaseStep
import CR.EndPhaseResolution
import CR.APNAPEffects
import CR.KwVisitLoop
import CR.Provoke
import CR.Visibility
import CR.CovW3_K01
import CR.CovW0_K25
import CR.CovW1_K09
import CR.ActEv
import CR.CZDeck
import CR.CastSacCost
import CR.CovW2_K22e
import CR.CovW3_K15b
import CR.CovW3_K21c
import CR.CovW3_K21d
import CR.CovW3_K21h
import CR.CovW3_K26
import CR.CovW3_K26c
import CR.DmgLoop
import CR.DungeonLoop
import CR.EffWinLose
import CR.EnterTF
import CR.Game
import CR.GameLeaveAll
import CR.GameSpell
import CR.GameValidAllP1
import CR.KwActs
import CR.KwCompleatedLoop
import CR.KwConvokeLoop
import CR.KwHarmonizeTap
import CR.KwInstancesPaid
import CR.KwSector
import CR.KwSneak
import CR.KwSpeed
import CR.Phasing
import CR.PregameV
import CR.ReplGame
import CR.RevealLoop
import CR.ReflexiveTrigger
import CR.RandomLoop
import CR.SpecialLater
import CR.UNowPT
import CR.TimeTravel
import CR.ObjectNames
import CR.AttackTargets
/-!
# R8: extension tags never collide

Every named Game.ext / Event.ext tag of the project and every literal tag used in the code (Game.ext 10,
11, 12, 52, 55, 104; Event.ext 13, 54, 7095), in one list, with a decide-proof that the list has no
duplicates. CovW1_K09.shTag is DmgLoop.repTag (the same store, by design); CovW3_K21.evTag is ActEv.evTag
(one event tag, disjoint verb codes 1-3 vs 10-19). A new tag goes into this list (kernel/notes/ext-tags.md).
-/
namespace CR.ExtTags

def tags : List Nat := [
  CR.RevealLoop.revTag,
  CR.KwSpeed.spTag,
  CR.SpecialLater.slTag,
  CR.KwSector.secTag,
  CR.KwConvokeLoop.cvTag,
  CR.EnterTF.etfTag,
  CR.CastSacCost.xsTag,
  CR.KwInstancesPaid.payTag,
  CR.KwActs.actTag,
  CR.EffWinLose.drawTag,
  CR.Gm.impPaidTag,
  CR.Gm.impCardTag,
  CR.KwSneak.sneakCardTag,
  CR.KwSneak.sneakTgtTag,
  CR.DungeonLoop.dngTag,
  CR.Gm.repTag,
  CR.UNowPT.ptTag,
  CR.CovW2_K22e.impTag,
  CR.GameValidAll.loreTag,
  CR.Gm.phUntilTag,
  CR.ActEv.evTag,
  CR.CovW3_K26.monTag,
  CR.CovW3_K26.iniTag,
  CR.CovW3_K15b.raTag,
  CR.CovW3_K21c.pairTag,
  CR.CovW3_K21d.champTag,
  CR.CovW3_K26c.cityTag,
  CR.Gm.lsTag,
  CR.ReplGame.rTag,
  CR.CZDeck.upTag,
  CR.CZDeck.evTag,
  CR.CZDeck.chaosTag,
  CR.CZDeck.pwTag,
  CR.CZDeck.botTag,
  CR.CZDeck.archTag,
  CR.CZDeck.litTag,
  CR.CZDeck.visitTag,
  CR.PregameV.consTag,
  CR.PregameV.agendaTag,
  80,   -- Sticker.sTag (module not registered)
  81,   -- Sticker.accTag
  CR.CZDeck.deckTag,
  CR.CovW3_K21h.hauntTag,
  CR.Gm.phyTag,
  CR.KwHarmonizeTap.hmTag,
  CR.ReplGame.prevTag,
  CR.ReplGame.skTag,
  CR.Gm.entTag,   -- 91: the entry record (R9)
  92,   -- R9: escapes-with card rows (Gm.EntR.escC)
  CR.Gm.costTag,   -- 93: R9 the cost record
  CR.PregameV.companionTag,
  CR.PregameV.stickerSheetTag,
  CR.ManaCast.manaGainTag,
  CR.ManaCast.manaDrainTag,
  CR.CZDeck.planarRollTag,
  CR.GameValidAll.triggerTargetRangeTag,
  CR.PregameV.companionUsedTag,
  CR.GameValidStack.stackRestrictionTag,
  CR.GameValidStack.unblockableQualityTag,
  CR.CZDeck.sharedPlanarTag,
  CR.Gm.battleProtectorTag,
  CR.Gm.grandMeleeTag,
  CR.Gm.concurrentBattleAttacksTag,
  CR.Gm.concurrentSiegeTriggersTag,
  CR.Gm.adventurePlayTag,
  CR.GameValidStack.reboundConfigTag,
  CR.GameValidStack.reboundReceiptTag,
  CR.Gm.concurrentSectorAbilityTag,
  CR.GameValidAll.fusedResolutionTag,
  CR.GameValidAll.fusedTargetTag,
  CR.GameValidAll.fusedTargetChoiceTag,
  CR.GameValidAll.normalResolutionCostTag,
  CR.GameValidStack.entersPreparedTag,
  CR.Mad.madnessFlagsTag,
  CR.CZDeck.planeswalkingRowTag,
  CR.PregameV.openingPhenomenonTag,
  Gm.counterStampTag,
  CR.CZDeck.planarPrimaryTag,
  CR.CZDeck.attractionOpenedTag,
  CR.CZDeck.attractionLightsTag,
  CR.ReplGame.astrotoriumBackTag,
  CR.ReplGame.attractionJunkyardTag,
  CR.GameValidAll.faceTurnTag,
  CR.DungeonLoop.dungeonRoomTag,
  CR.DungeonLoop.dungeonRoomRowsTag,
  CR.TimeTravel.lastExileTimeTag,
  Gm.suspendFlagTag,
  CR.GameValidAll.exertTag,
  CR.CovW0_K25.monstrousTag,
  CR.GameValidStack.ringEmblemNameTag,
  Gm.detainTag,
  CR.ManaCast.manaDoubleTag,
  CR.CovW3_K01.voteEventTag,
  CR.Visibility.topVisibilityTag,
  Gm.noRegenerationTag,
  Gm.keywordBanTag,
  Gm.entryCounterPlacerTag,
  Gm.entryCounterChoiceTag,
  CR.ReflexiveTrigger.eventTag,
  CR.GameValidAll.stateTriggerTag,
  CR.GameValidStack.resolutionEventTag,
  CR.GameValidAll.hybridCastChoiceTag,
  CR.GameValidAll.graveDiscardChoiceTag,
  CR.GameValidAll.extraGraveCastTag,
  CR.GameValidAll.graveCastChoiceTag,
  CR.GameValidAll.beamChoiceTag,
  CR.GameValidStack.resolvingAbilityControllerTag,
  CR.GameValidAll.turnResolutionStartTag,
  CR.GameValidAll.lastTurnHistoryTag,
  Gm.activationXChoiceTag,
  CR.GameValidStack.resolvingActivationXTag,
  CR.GameValidStack.crewResolutionEventTag,
  CR.KwVisitLoop.warpedExileTag,
  CR.PlayerControl.tag,
  CR.GameValid.APNAPEffects.hiddenChoiceTag,
  CR.ExcessCombat.tag,
  CR.EndPhaseResolution.requestTag,
  CR.AfterPhaseStep.tag,
  Gm.regeneratedTag,
  Gm.faceTurnRestrictionTag,
  Gm.battlefieldEntryTag,
  CR.GameValidAll.turnUpXTag,
  CR.GameValidAll.faceUpEventTag,
  Gm.expendTag,
  Gm.descentTag,
  Gm.discardReceiptTag,
  Gm.modalCastTag,
  Gm.dilemmaTag,
  Gm.tokenEntryTag,
  CR.ReplGame.tokenCreationTag,
  CR.GameValidAll.exileCastQualityTag,
  Gm.interchangeableNameTag,
  Gm.counterPlacementEventTag,
  CR.GameValidAll.combatHitGroupTag,
  Gm.crewBanTag,
  CR.RandomLoop.coinOutcomeTag,
  Gm.anyTypeCastTag,
  UNow.levelGrantTag,
  Gm.sbaGraveyardTag,
  Gm.graveyardOrderTag,
  Gm.graveyardRanksTag,
  Gm.castColorTag,
  Gm.assistColorsTag,
  Gm.faceDownSpellCopyTag,
  CR.GameValidAll.conspireChoiceTag,
  CR.GameValidStack.demonstrateChoiceTag,
  Gm.phaseControllerTag,
  CR.GameValidAll.optionalUntapTag,
  Gm.phaseMissedTurnTag,
  Gm.attachmentProtectionTag,
  CR.ReplGame.commanderOutsideTag,
  CR.GameValidStack.resolvingDelayTag,
  CR.GameValidStack.evokePaidTag,
  CR.Prov.provokeTag,
  CR.GameValidStack.battleDefenderEventTag,
  CR.GameValidStack.hadToAttackTag,
  CR.GameValidStack.attacksPlayerAloneTag,
  CR.GameValidStack.mustAttackEffectTag,
  CR.GameValidStack.blocksAloneTag,
  Gm.forecastRevealTag,
  CR.GameValidAll.blockCountEventTag,
  CR.GameValidAll.blockCapacityTag,
  CR.GameValidAll.epicCastBanTag,
  CR.GameLeaveAll.departedInfoTag,
  CR.GameValidStack.resolvingAbilityGrantTag,
  Gm.anteTag,
  Gm.activationManaTag,
  CR.GameValidAll.activationOpponentTag,
  CR.GameValidAll.freeTransformedTag,
  CR.ObjectNames.nameSettingTag,
  CR.Gm.attackExceptionTag,
  CR.GameValid.dungeonOutsideTag,
  CR.GameValidAll.resolutionCastCostTag,
  CR.ReplGame.exileReturnLinkTag,
  CR.ReplGame.preventionAttemptTag,
  CR.ReplGame.discardInstructionTag,
  CR.GameLeaveAll.removedAnteTag,
  10, 11, 12, 52, 55, 104, 13, 54, 7095]

theorem shTag_repTag : CovW1_K09.shTag = Gm.repTag := rfl

set_option maxRecDepth 4096 in
/-- THEOREM (R8): no two extension tags are equal -/
theorem tags_nodup : tags.Nodup := by decide

set_option maxRecDepth 4096 in
/-- R9: every tag number the sources use (grep in kernel/notes/ext-tags.md) is a listed tag -/
theorem tags_cover : ∀ t ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 40, 41, 52, 54, 55, 56, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 177, 178, 179, 180, 181, 182, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 7095] : List Nat), t ∈ tags := by decide

end CR.ExtTags
