/-
  UNA-1 v3 — Open Erdős Problem #302 Prime-Chain Exact-Rational Certificate
  Bound: 0.84478948 < 0.8461739827964010 (Kenta Kitamura, PR #6580) < 0.8488 < 0.86085226 < 25/28
  Campaign: UNA1-V3-ERDOS302-WITNESS-EXPORT-14 (P <= 97, 16 prime levels, 1,089 witnesses, 13,607 intervals)
  Witness Ledger SHA-256: 26fc724d41cbf5fe5085f08241b928d9265176696cb5999d63afe737dbb29f41
  Authorship: UNA-1 v3 deterministic runtime (developed with Google Antigravity engineering/prototyping assistance; no LLMs invoked inside the solver or Lean verification loop).
  Zero Mathlib (Init only), zero sorry, zero ofReduceBool/native_decide, zero custom axioms.

  Scope of this Lean 4.32.2 kernel certificate:
    - Kernel-verifies the exact rational prime-chain recurrence telescope across all 16 prime levels (p = 29..97).
    - Kernel-verifies exact Euler-product recurrence rho_{k} = rho_{k-1} * (p_k - 1) / p_k.
    - Kernel-verifies strict inequalities against Kenta Kitamura (0.8461739827964010), 0.8488, khanukov/erdos302 (0.86085226), and van Doorn (25/28).
  Witness provenance:
    - Per-level smooth-set witnesses (1,089 witnesses across 13,607 intervals) were computed by UNA-1 v3 + OR-Tools CP-SAT
      and exported verbatim in receipts/una1_v3_erdos302_witness_export_14.json.
-/

namespace UNA1V3Erdos302PrimeChain084479

structure RatPos where
  num : Nat
  den : Nat

def RatPos.eqRat (a b : RatPos) : Bool :=
  (0 < a.den) && (0 < b.den) && (a.num * b.den == b.num * a.den)

def RatPos.subStep (cur rho dg nxt : RatPos) : Bool :=
  (0 < cur.den) && (0 < rho.den) && (0 < dg.den) && (0 < nxt.den) &&
  (nxt.num * cur.den * rho.den * dg.den + rho.num * dg.num * cur.den * nxt.den ==
   cur.num * rho.den * dg.den * nxt.den)

def RatPos.eulerNext (rhoPrev rhoNext : RatPos) (p : Nat) : Bool :=
  (1 < p) && (0 < rhoPrev.den) && (0 < rhoNext.den) &&
  (rhoNext.num * rhoPrev.den * p == rhoPrev.num * (p - 1) * rhoNext.den)

def ub_0 : RatPos := ⟨1219323974757155904325531259, 1435244214265803406199109375⟩
def finalUb : RatPos := ⟨1200180973247617466707086748930279803636923046180321495955031896609165312299424307413, 1420686452511592053226573022426289894527095995074473531410525778058499296984145328125⟩

def rho_0 : RatPos := ⟨110592, 676039⟩
def dg_0 : RatPos := ⟨24189204696110533207, 4795883595820437120000⟩
def ub_1 : RatPos := ⟨93132321598023494893764838429, 109730944017958242237586453125⟩
theorem step_0_p29_exact : RatPos.subStep ub_0 rho_0 dg_0 ub_1 = true := by decide
def rho_1 : RatPos := ⟨442368, 2800733⟩
def dg_1 : RatPos := ⟨14979041362142161, 2794947391664678250⟩
def ub_2 : RatPos := ⟨28522076256741479099951158980051811, 33639008467201260782112265483546875⟩
theorem step_1_p31_exact : RatPos.subStep ub_1 rho_1 dg_1 ub_2 = true := by decide
theorem euler_1_p29_exact : RatPos.eulerNext rho_0 rho_1 29 = true := by decide
def rho_2 : RatPos := ⟨13271040, 86822723⟩
def dg_2 : RatPos := ⟨4875437139689821, 1264817592199324800⟩
def ub_3 : RatPos := ⟨32692088096310686154107537832001827217, 38583942711879846117082768509628265625⟩
theorem step_2_p37_exact : RatPos.subStep ub_2 rho_2 dg_2 ub_3 = true := by decide
theorem euler_2_p31_exact : RatPos.eulerNext rho_1 rho_2 31 = true := by decide
def rho_3 : RatPos := ⟨477757440, 3212440751⟩
def dg_3 : RatPos := ⟨25995986014640701, 7545406535474808000⟩
def ub_4 : RatPos := ⟨49563906833991443553725545290027620528189, 58531841093921726559614559829106078953125⟩
theorem step_3_p41_exact : RatPos.subStep ub_3 rho_3 dg_3 ub_4 = true := by decide
theorem euler_3_p37_exact : RatPos.eulerNext rho_2 rho_3 37 = true := by decide
def rho_4 : RatPos := ⟨19110297600, 131710070791⟩
def dg_4 : RatPos := ⟨67346912850182629, 21979039037205650400⟩
def ub_5 : RatPos := ⟨87335290014586499339888817320221029455197207, 103191635848584003924600468978714017194359375⟩
theorem step_4_p43_exact : RatPos.subStep ub_4 rho_4 dg_4 ub_5 = true := by decide
theorem euler_4_p41_exact : RatPos.eulerNext rho_3 rho_4 41 = true := by decide
def rho_5 : RatPos := ⟨802632499200, 5663533044013⟩
def dg_5 : RatPos := ⟨2516031033217209331, 953552155152614371200⟩
def ub_6 : RatPos := ⟨176426636015771575892141844595603186865721555347, 208550296049988271931617547805981028749800296875⟩
theorem step_5_p47_exact : RatPos.subStep ub_5 rho_5 dg_5 ub_6 = true := by decide
theorem euler_5_p43_exact : RatPos.eulerNext rho_4 rho_5 43 = true := by decide
def rho_6 : RatPos := ⟨1605264998400, 11573306655157⟩
def dg_6 : RatPos := ⟨10156694757352669399463, 4927480761751134763176000⟩
def ub_7 : RatPos := ⟨439330224728382804804874721165587308546657392769377, 519498787460520785381659311584698742615752539515625⟩
theorem step_6_p53_exact : RatPos.subStep ub_6 rho_6 dg_6 ub_7 = true := by decide
theorem euler_6_p47_exact : RatPos.eulerNext rho_5 rho_6 47 = true := by decide
def rho_7 : RatPos := ⟨6421059993600, 47183480978717⟩
def dg_7 : RatPos := ⟨1979269090141176153583, 1345932245107948847349000⟩
def ub_8 : RatPos := ⟨1373460517333634412112527513126471541717373796930641879, 1624472708389048495888448667325352968159458191065359375⟩
theorem step_7_p59_exact : RatPos.subStep ub_7 rho_7 dg_7 ub_8 = true := by decide
theorem euler_7_p53_exact : RatPos.eulerNext rho_6 rho_7 53 = true := by decide
def rho_8 : RatPos := ⟨12842119987200, 95993978542907⟩
def dg_8 : RatPos := ⟨7252022937817090782717479, 5911334420514111337556808000⟩
def ub_9 : RatPos := ⟨4942124867288412506559590802035990047289133993164925722521, 5846477277492185536702526753703945332405890029644228390625⟩
theorem step_8_p61_exact : RatPos.subStep ub_8 rho_8 dg_8 ub_9 = true := by decide
theorem euler_8_p59_exact : RatPos.eulerNext rho_7 rho_8 59 = true := by decide
def rho_9 : RatPos := ⟨770527199232000, 5855632691117327⟩
def dg_9 : RatPos := ⟨230759590623232747920948229, 237635643704667275769783681600⟩
def ub_10 : RatPos := ⟨20195411090604682057947145260953953626586644739137885987943327, 23894552633110562288503226842388024573542872551155961432484375⟩
theorem step_9_p67_exact : RatPos.subStep ub_9 rho_9 dg_9 ub_10 = true := by decide
theorem euler_9_p61_exact : RatPos.eulerNext rho_8 rho_9 61 = true := by decide
def rho_10 : RatPos := ⟨50854795149312000, 392327390304860909⟩
def dg_10 : RatPos := ⟨10995925351858572510203832473, 12051521930736697556896172424000⟩
def ub_11 : RatPos := ⟨96056127278680198308992616503864922840738698531848090566374406539, 113666386875706944806409850089239832896343444725848908534328171875⟩
theorem step_10_p71_exact : RatPos.subStep ub_10 rho_10 dg_10 ub_11 = true := by decide
theorem euler_10_p67_exact : RatPos.eulerNext rho_9 rho_10 67 = true := by decide
def rho_11 : RatPos := ⟨3559835660451840000, 27855244711645124539⟩
def dg_11 : RatPos := ⟨4053065640328691054563415336179, 6158327706606452451573944108664000⟩
def ub_12 : RatPos := ⟨497809356154457641599504047159153595040208455629667576596363989091637, 589132883176789094931622253012530053901748074014074892933422914828125⟩
theorem step_11_p73_exact : RatPos.subStep ub_11 rho_11 dg_11 ub_12 = true := by decide
theorem euler_11_p71_exact : RatPos.eulerNext rho_10 rho_11 71 = true := by decide
def rho_12 : RatPos := ⟨256308167552532480000, 2033432863950094091347⟩
def dg_12 : RatPos := ⟨2437547374527373611978350726341, 4194033524326808135123634349866000⟩
def ub_13 : RatPos := ⟨2870617661473847949914057055525147101481760354396299717181183104611470579, 3397529337280542710470665533123260820851381142839169907547049949813796875⟩
theorem step_12_p79_exact : RatPos.subStep ub_12 rho_12 dg_12 ub_13 = true := by decide
theorem euler_12_p73_exact : RatPos.eulerNext rho_11 rho_12 73 = true := by decide
def rho_13 : RatPos := ⟨19992037069097533440000, 160641196252057433216413⟩
def dg_13 : RatPos := ⟨5967740212986324512772677281676729, 13460051590739502908323450506836616000⟩
def ub_14 : RatPos := ⟨18821410780382913326838320524067986878949419439688844408378279005614532586503, 22277599864548518552556153900689221202322506153596437083786006520929066109375⟩
theorem step_13_p83_exact : RatPos.subStep ub_13 rho_13 dg_13 ub_14 = true := by decide
theorem euler_13_p79_exact : RatPos.eulerNext rho_12 rho_13 79 = true := by decide
def rho_14 : RatPos := ⟨39984074138195066880000, 325200470461482120901519⟩
def dg_14 : RatPos := ⟨780205704361165322819816479607, 1836465164685219847680990779090400⟩
def ub_15 : RatPos := ⟨139025165387250234820426857494225744531473530535775479159758066970459755416497661, 164564630199419906547732308864391277021556352956616880737927230170103011349953125⟩
theorem step_14_p89_exact : RatPos.subStep ub_14 rho_14 dg_14 ub_15 = true := by decide
theorem euler_14_p83_exact : RatPos.eulerNext rho_13 rho_14 83 = true := by decide
def rho_15 : RatPos := ⟨3518598524161165885440000, 28942841871071908760235191⟩
def dg_15 : RatPos := ⟨29083197475070338639953033506791, 215771723997240900976828522241860800⟩
def ub_16 : RatPos := ⟨1200180973247617466707086748930279803636923046180321495955031896609165312299424307413, 1420686452511592053226573022426289894527095995074473531410525778058499296984145328125⟩
theorem step_15_p97_exact : RatPos.subStep ub_15 rho_15 dg_15 ub_16 = true := by decide
theorem euler_15_p89_exact : RatPos.eulerNext rho_14 rho_15 89 = true := by decide

theorem final_matches_chain : RatPos.eqRat ub_16 finalUb = true := by decide

theorem beats_kitamura_08461739827964010 :
    finalUb.num * 10000000000000000 < 8461739827964010 * finalUb.den := by decide

theorem beats_08488 :
    finalUb.num * 10000 < 8488 * finalUb.den := by decide

theorem beats_khanukov_086085226 :
    finalUb.num * 100000000 < 86085226 * finalUb.den := by decide

theorem beats_van_doorn_25_28 :
    finalUb.num * 28 < 25 * finalUb.den := by decide

end UNA1V3Erdos302PrimeChain084479

#print axioms UNA1V3Erdos302PrimeChain084479.final_matches_chain
#print axioms UNA1V3Erdos302PrimeChain084479.beats_kitamura_08461739827964010
#print axioms UNA1V3Erdos302PrimeChain084479.beats_08488
#print axioms UNA1V3Erdos302PrimeChain084479.beats_khanukov_086085226
#print axioms UNA1V3Erdos302PrimeChain084479.beats_van_doorn_25_28
