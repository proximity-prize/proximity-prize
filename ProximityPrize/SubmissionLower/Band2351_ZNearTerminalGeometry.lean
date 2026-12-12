import ProximityPrize.SubmissionLower.Band2351_ZOpt6972FastCover
import ProximityPrize.SubmissionLower.Band2351_ZPack0642
import ProximityPrize.SubmissionLower.Band2351_ZPack0560
import ProximityPrize.SubmissionLower.Band2351_ZPack0632
import ProximityPrize.SubmissionLower.Band2351_ZPack0558
import ProximityPrize.SubmissionLower.Band2351_ZPack0559
import ProximityPrize.SubmissionLower.Band2351_ZPack0590
import ProximityPrize.SubmissionLower.Band2351_ZPack0534
import ProximityPrize.SubmissionLower.Band2351_ZFastCeil
import ProximityPrize.SubmissionLower.Band2351_ZFastHist
import ProximityPrize.SubmissionLower.Band2351_ZFastPrice
import ProximityPrize.SubmissionLower.Band2351_ZOdeSurfaceBridge
import ProximityPrize.SubmissionLower.Band2351_ZPack0589
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Band2351_ZPack0520
import ProximityPrize.SubmissionLower.Band2351_ZNearBook
import ProximityPrize.SubmissionLower.Band2351_ZNativeAffineTariff
import ProximityPrize.SubmissionLower.Band2351_ZNearTerminalFacts
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertBidegree
import ProximityPrize.SubmissionLower.R6966ProofWordSurfaceMarks
import ArkLib.ToMathlib.RingTheory.MvPolynomial.MonomialMap
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertComap
import ProximityPrize.SubmissionLower.R6966ProofPhysicalHelperTariff
import ProximityPrize.SubmissionLower.R6966ProofNativeWitnessBank
import ProximityPrize.SubmissionLower.R6966ProofSpreadInterval
import ProximityPrize.SubmissionLower.R6966ProofPadeResidualBank

set_option Elab.async false

namespace B2351

set_option Elab.async false

-- merged module Z6969Pack0633
section Merged_Z6969Pack0633

set_option Elab.async false













end Merged_Z6969Pack0633

-- merged module Z6969Pack0618
section Merged_Z6969Pack0618

set_option Elab.async false

-- Source: Research6969.PackedRanks360To362
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks360To362
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment9628_2118 : P1_7_1.groupedPoleMoment 9628 2118 ≤ 238575106344005 :=
  _root_.B2351.PoleAffine6970.certified 9628 2118 238575106344005 (by decide) (by decide +kernel)

theorem moment9629_2077 : P1_7_1.groupedPoleMoment 9629 2077 ≤ 235044796335102 :=
  _root_.B2351.PoleAffine6970.certified 9629 2077 235044796335102 (by decide) (by decide +kernel)

theorem moment11575_2548 : P1_7_1.groupedPoleMoment 11575 2548 ≤ 498569901356632 :=
  _root_.B2351.PoleAffine6970.certified 11575 2548 498569901356632 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks360To362

namespace Research6969.PackedRanks.PackedRanks360To362
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank360 (u:ℕ) : P3_7_1.BankOK (bank360 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank360 u).shape (by change 2*2118≤6900;decide) (by change 6900+2118≤9628+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118=6*9997036108906496:=by decide
  change 6*P1_7_1.nodeRows (bank360 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank360 u).shape=262144*P1_7_1_2.sixPerNode (6900-2*2118) 2118 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank360 u).shape=9997036108906496; omega, moment9628_2118,by change 9628<K1.p;decide⟩
theorem rank361 (u:ℕ) : P3_7_1.BankOK (bank361 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank361 u).shape (by change 2*2077≤6900;decide) (by change 6900+2077≤9629+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (6900-2*2077) 2077=6*9849424459857920:=by decide
  change 6*P1_7_1.nodeRows (bank361 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank361 u).shape=262144*P1_7_1_2.sixPerNode (6900-2*2077) 2077 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank361 u).shape=9849424459857920; omega, moment9629_2077,by change 9629<K1.p;decide⟩
theorem rank362 (u:ℕ) : P3_7_1.BankOK (bank362 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank362 u).shape (by change 2*2548≤8300;decide) (by change 8300+2548≤11575+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656:=by decide
  change 6*P1_7_1.nodeRows (bank362 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank362 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank362 u).shape=17399709518790656; omega, moment11575_2548,by change 11575<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks360To362

end Merged_Z6969Pack0618

-- merged module Z6969Pack0619
section Merged_Z6969Pack0619

set_option Elab.async false

-- Source: Research6969.PackedRanks363To365
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks363To365
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment11575_2615 : P1_7_1.groupedPoleMoment 11575 2615 ≤ 508734991702659 :=
  _root_.B2351.PoleAffine6970.certified 11575 2615 508734991702659 (by decide) (by decide +kernel)

theorem moment11577_2498 : P1_7_1.groupedPoleMoment 11577 2498 ≤ 491197457313663 :=
  _root_.B2351.PoleAffine6970.certified 11577 2498 491197457313663 (by decide) (by decide +kernel)

theorem moment11577_2548 : P1_7_1.groupedPoleMoment 11577 2548 ≤ 498847383098023 :=
  _root_.B2351.PoleAffine6970.certified 11577 2548 498847383098023 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks363To365

namespace Research6969.PackedRanks.PackedRanks363To365
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank363 (u:ℕ) : P3_7_1.BankOK (bank363 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank363 u).shape (by change 2*2615≤8300;decide) (by change 8300+2615≤11575+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615=6*17745461310914560:=by decide
  change 6*P1_7_1.nodeRows (bank363 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank363 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank363 u).shape=17745461310914560; omega, moment11575_2615,by change 11575<K1.p;decide⟩
theorem rank364 (u:ℕ) : P3_7_1.BankOK (bank364 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank364 u).shape (by change 2*2498≤8300;decide) (by change 8300+2498≤11577+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056:=by decide
  change 6*P1_7_1.nodeRows (bank364 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank364 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank364 u).shape=17139238515245056; omega, moment11577_2498,by change 11577<K1.p;decide⟩
theorem rank365 (u:ℕ) : P3_7_1.BankOK (bank365 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank365 u).shape (by change 2*2548≤8300;decide) (by change 8300+2548≤11577+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656:=by decide
  change 6*P1_7_1.nodeRows (bank365 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank365 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank365 u).shape=17399709518790656; omega, moment11577_2548,by change 11577<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks363To365

end Merged_Z6969Pack0619

-- merged module Z6969Pack0620
section Merged_Z6969Pack0620

set_option Elab.async false

-- Source: Research6969.PackedRanks366To368
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks366To368
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment11577_2615 : P1_7_1.groupedPoleMoment 11577 2615 ≤ 509018341309343 :=
  _root_.B2351.PoleAffine6970.certified 11577 2615 509018341309343 (by decide) (by decide +kernel)

theorem moment11579_2498 : P1_7_1.groupedPoleMoment 11579 2498 ≤ 491470625461013 :=
  _root_.B2351.PoleAffine6970.certified 11579 2498 491470625461013 (by decide) (by decide +kernel)

theorem moment11579_2548 : P1_7_1.groupedPoleMoment 11579 2548 ≤ 499124969898998 :=
  _root_.B2351.PoleAffine6970.certified 11579 2548 499124969898998 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks366To368

namespace Research6969.PackedRanks.PackedRanks366To368
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank366 (u:ℕ) : P3_7_1.BankOK (bank366 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank366 u).shape (by change 2*2615≤8300;decide) (by change 8300+2615≤11577+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615=6*17745461310914560:=by decide
  change 6*P1_7_1.nodeRows (bank366 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank366 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank366 u).shape=17745461310914560; omega, moment11577_2615,by change 11577<K1.p;decide⟩
theorem rank367 (u:ℕ) : P3_7_1.BankOK (bank367 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank367 u).shape (by change 2*2498≤8300;decide) (by change 8300+2498≤11579+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056:=by decide
  change 6*P1_7_1.nodeRows (bank367 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank367 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank367 u).shape=17139238515245056; omega, moment11579_2498,by change 11579<K1.p;decide⟩
theorem rank368 (u:ℕ) : P3_7_1.BankOK (bank368 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank368 u).shape (by change 2*2548≤8300;decide) (by change 8300+2548≤11579+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656:=by decide
  change 6*P1_7_1.nodeRows (bank368 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank368 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank368 u).shape=17399709518790656; omega, moment11579_2548,by change 11579<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks366To368

end Merged_Z6969Pack0620

-- merged module Z6969Pack0621
section Merged_Z6969Pack0621

set_option Elab.async false

-- Source: Research6969.PackedRanks369To371
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks369To371
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment11579_2615 : P1_7_1.groupedPoleMoment 11579 2615 ≤ 509301798386539 :=
  _root_.B2351.PoleAffine6970.certified 11579 2615 509301798386539 (by decide) (by decide +kernel)

theorem moment11580_2548 : P1_7_1.groupedPoleMoment 11580 2548 ≤ 499263802703202 :=
  _root_.B2351.PoleAffine6970.certified 11580 2548 499263802703202 (by decide) (by decide +kernel)

theorem moment11581_2498 : P1_7_1.groupedPoleMoment 11581 2498 ≤ 491743896877039 :=
  _root_.B2351.PoleAffine6970.certified 11581 2498 491743896877039 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks369To371

namespace Research6969.PackedRanks.PackedRanks369To371
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank369 (u:ℕ) : P3_7_1.BankOK (bank369 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank369 u).shape (by change 2*2615≤8300;decide) (by change 8300+2615≤11579+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615=6*17745461310914560:=by decide
  change 6*P1_7_1.nodeRows (bank369 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank369 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2615) 2615 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank369 u).shape=17745461310914560; omega, moment11579_2615,by change 11579<K1.p;decide⟩
theorem rank370 (u:ℕ) : P3_7_1.BankOK (bank370 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank370 u).shape (by change 2*2548≤8300;decide) (by change 8300+2548≤11580+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656:=by decide
  change 6*P1_7_1.nodeRows (bank370 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank370 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank370 u).shape=17399709518790656; omega, moment11580_2548,by change 11580<K1.p;decide⟩
theorem rank371 (u:ℕ) : P3_7_1.BankOK (bank371 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank371 u).shape (by change 2*2498≤8300;decide) (by change 8300+2498≤11581+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056:=by decide
  change 6*P1_7_1.nodeRows (bank371 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank371 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank371 u).shape=17139238515245056; omega, moment11581_2498,by change 11581<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks369To371

end Merged_Z6969Pack0621

-- merged module Z6969Pack0622
section Merged_Z6969Pack0622

set_option Elab.async false

-- Source: Research6969.PackedRanks372To374
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks372To374
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment11581_2548 : P1_7_1.groupedPoleMoment 11581 2548 ≤ 499402661779949 :=
  _root_.B2351.PoleAffine6970.certified 11581 2548 499402661779949 (by decide) (by decide +kernel)

theorem moment11582_2498 : P1_7_1.groupedPoleMoment 11582 2498 ≤ 491880571317053 :=
  _root_.B2351.PoleAffine6970.certified 11582 2498 491880571317053 (by decide) (by decide +kernel)

theorem moment11582_2548 : P1_7_1.groupedPoleMoment 11582 2548 ≤ 499541547131788 :=
  _root_.B2351.PoleAffine6970.certified 11582 2548 499541547131788 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks372To374

namespace Research6969.PackedRanks.PackedRanks372To374
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank372 (u:ℕ) : P3_7_1.BankOK (bank372 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank372 u).shape (by change 2*2548≤8300;decide) (by change 8300+2548≤11581+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656:=by decide
  change 6*P1_7_1.nodeRows (bank372 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank372 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank372 u).shape=17399709518790656; omega, moment11581_2548,by change 11581<K1.p;decide⟩
theorem rank373 (u:ℕ) : P3_7_1.BankOK (bank373 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank373 u).shape (by change 2*2498≤8300;decide) (by change 8300+2498≤11582+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498=6*17139238515245056:=by decide
  change 6*P1_7_1.nodeRows (bank373 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank373 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2498) 2498 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank373 u).shape=17139238515245056; omega, moment11582_2498,by change 11582<K1.p;decide⟩
theorem rank374 (u:ℕ) : P3_7_1.BankOK (bank374 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank374 u).shape (by change 2*2548≤8300;decide) (by change 8300+2548≤11582+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548=6*17399709518790656:=by decide
  change 6*P1_7_1.nodeRows (bank374 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank374 u).shape=262144*P1_7_1_2.sixPerNode (8300-2*2548) 2548 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank374 u).shape=17399709518790656; omega, moment11582_2548,by change 11582<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks372To374

end Merged_Z6969Pack0622

-- merged module Z6969Pack0623
section Merged_Z6969Pack0623

set_option Elab.async false

-- Source: Research6969.PackedRanks375To377
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks375To377
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment13948_3070 : P1_7_1.groupedPoleMoment 13948 3070 ≤ 1050983571587703 :=
  _root_.B2351.PoleAffine6970.certified 13948 3070 1050983571587703 (by decide) (by decide +kernel)

theorem moment13948_3150 : P1_7_1.groupedPoleMoment 13948 3150 ≤ 1072221490229155 :=
  _root_.B2351.PoleAffine6970.certified 13948 3150 1072221490229155 (by decide) (by decide +kernel)

theorem moment13950_3070 : P1_7_1.groupedPoleMoment 13950 3070 ≤ 1051468979452278 :=
  _root_.B2351.PoleAffine6970.certified 13950 3070 1051468979452278 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks375To377

namespace Research6969.PackedRanks.PackedRanks375To377
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank375 (u:ℕ) : P3_7_1.BankOK (bank375 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank375 u).shape (by change 2*3070≤10000;decide) (by change 10000+3070≤13948+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480:=by decide
  change 6*P1_7_1.nodeRows (bank375 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank375 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank375 u).shape=30428373265940480; omega, moment13948_3070,by change 13948<K1.p;decide⟩
theorem rank376 (u:ℕ) : P3_7_1.BankOK (bank376 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank376 u).shape (by change 2*3150≤10000;decide) (by change 10000+3150≤13948+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150=6*31027650042265600:=by decide
  change 6*P1_7_1.nodeRows (bank376 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank376 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank376 u).shape=31027650042265600; omega, moment13948_3150,by change 13948<K1.p;decide⟩
theorem rank377 (u:ℕ) : P3_7_1.BankOK (bank377 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank377 u).shape (by change 2*3070≤10000;decide) (by change 10000+3070≤13950+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480:=by decide
  change 6*P1_7_1.nodeRows (bank377 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank377 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank377 u).shape=30428373265940480; omega, moment13950_3070,by change 13950<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks375To377

end Merged_Z6969Pack0623

-- merged module Z6969Pack0624
section Merged_Z6969Pack0624

set_option Elab.async false

-- Source: Research6969.TransitionBankChecks20
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Research6969.TransitionBanks
open _root_.Research6969
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)

theorem rank360 (u : ℕ) : P3_7_1.BankOK (bank360 u) :=
  PackedRanks.PackedRanks360To362.rank360 u
theorem rank361 (u : ℕ) : P3_7_1.BankOK (bank361 u) :=
  PackedRanks.PackedRanks360To362.rank361 u
theorem rank362 (u : ℕ) : P3_7_1.BankOK (bank362 u) :=
  PackedRanks.PackedRanks360To362.rank362 u
theorem rank363 (u : ℕ) : P3_7_1.BankOK (bank363 u) :=
  PackedRanks.PackedRanks363To365.rank363 u
theorem rank364 (u : ℕ) : P3_7_1.BankOK (bank364 u) :=
  PackedRanks.PackedRanks363To365.rank364 u
theorem rank365 (u : ℕ) : P3_7_1.BankOK (bank365 u) :=
  PackedRanks.PackedRanks363To365.rank365 u
theorem rank366 (u : ℕ) : P3_7_1.BankOK (bank366 u) :=
  PackedRanks.PackedRanks366To368.rank366 u
theorem rank367 (u : ℕ) : P3_7_1.BankOK (bank367 u) :=
  PackedRanks.PackedRanks366To368.rank367 u
theorem rank368 (u : ℕ) : P3_7_1.BankOK (bank368 u) :=
  PackedRanks.PackedRanks366To368.rank368 u
theorem rank369 (u : ℕ) : P3_7_1.BankOK (bank369 u) :=
  PackedRanks.PackedRanks369To371.rank369 u
theorem rank370 (u : ℕ) : P3_7_1.BankOK (bank370 u) :=
  PackedRanks.PackedRanks369To371.rank370 u
theorem rank371 (u : ℕ) : P3_7_1.BankOK (bank371 u) :=
  PackedRanks.PackedRanks369To371.rank371 u
theorem rank372 (u : ℕ) : P3_7_1.BankOK (bank372 u) :=
  PackedRanks.PackedRanks372To374.rank372 u
theorem rank373 (u : ℕ) : P3_7_1.BankOK (bank373 u) :=
  PackedRanks.PackedRanks372To374.rank373 u
theorem rank374 (u : ℕ) : P3_7_1.BankOK (bank374 u) :=
  PackedRanks.PackedRanks372To374.rank374 u
theorem rank375 (u : ℕ) : P3_7_1.BankOK (bank375 u) :=
  PackedRanks.PackedRanks375To377.rank375 u
theorem rank376 (u : ℕ) : P3_7_1.BankOK (bank376 u) :=
  PackedRanks.PackedRanks375To377.rank376 u
theorem rank377 (u : ℕ) : P3_7_1.BankOK (bank377 u) :=
  PackedRanks.PackedRanks375To377.rank377 u
end Research6969.TransitionBanks

end Merged_Z6969Pack0624

-- merged module Z6969Pack0625
section Merged_Z6969Pack0625

set_option Elab.async false

-- Source: Research6969.PackedRanks378To380
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks378To380
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment13950_3150 : P1_7_1.groupedPoleMoment 13950 3150 ≤ 1072717072025530 :=
  _root_.B2351.PoleAffine6970.certified 13950 3150 1072717072025530 (by decide) (by decide +kernel)

theorem moment13952_3010 : P1_7_1.groupedPoleMoment 13952 3010 ≤ 1035886358306578 :=
  _root_.B2351.PoleAffine6970.certified 13952 3010 1035886358306578 (by decide) (by decide +kernel)

theorem moment13952_3070 : P1_7_1.groupedPoleMoment 13952 3070 ≤ 1051954539834997 :=
  _root_.B2351.PoleAffine6970.certified 13952 3070 1051954539834997 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks378To380

namespace Research6969.PackedRanks.PackedRanks378To380
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank378 (u:ℕ) : P3_7_1.BankOK (bank378 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank378 u).shape (by change 2*3150≤10000;decide) (by change 10000+3150≤13950+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150=6*31027650042265600:=by decide
  change 6*P1_7_1.nodeRows (bank378 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank378 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank378 u).shape=31027650042265600; omega, moment13950_3150,by change 13950<K1.p;decide⟩
theorem rank379 (u:ℕ) : P3_7_1.BankOK (bank379 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank379 u).shape (by change 2*3010≤10000;decide) (by change 10000+3010≤13952+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440:=by decide
  change 6*P1_7_1.nodeRows (bank379 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank379 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank379 u).shape=29974681586237440; omega, moment13952_3010,by change 13952<K1.p;decide⟩
theorem rank380 (u:ℕ) : P3_7_1.BankOK (bank380 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank380 u).shape (by change 2*3070≤10000;decide) (by change 10000+3070≤13952+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480:=by decide
  change 6*P1_7_1.nodeRows (bank380 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank380 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank380 u).shape=30428373265940480; omega, moment13952_3070,by change 13952<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks378To380

end Merged_Z6969Pack0625

-- merged module Z6969Pack0626
section Merged_Z6969Pack0626

set_option Elab.async false

-- Source: Research6969.PackedRanks381To383
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks381To383
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment13952_3150 : P1_7_1.groupedPoleMoment 13952 3150 ≤ 1073212809809009 :=
  _root_.B2351.PoleAffine6970.certified 13952 3150 1073212809809009 (by decide) (by decide +kernel)

theorem moment13953_3010 : P1_7_1.groupedPoleMoment 13953 3010 ≤ 1036125345444439 :=
  _root_.B2351.PoleAffine6970.certified 13953 3010 1036125345444439 (by decide) (by decide +kernel)

theorem moment13953_3070 : P1_7_1.groupedPoleMoment 13953 3070 ≤ 1052197377228338 :=
  _root_.B2351.PoleAffine6970.certified 13953 3070 1052197377228338 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks381To383

namespace Research6969.PackedRanks.PackedRanks381To383
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank381 (u:ℕ) : P3_7_1.BankOK (bank381 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank381 u).shape (by change 2*3150≤10000;decide) (by change 10000+3150≤13952+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150=6*31027650042265600:=by decide
  change 6*P1_7_1.nodeRows (bank381 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank381 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3150) 3150 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank381 u).shape=31027650042265600; omega, moment13952_3150,by change 13952<K1.p;decide⟩
theorem rank382 (u:ℕ) : P3_7_1.BankOK (bank382 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank382 u).shape (by change 2*3010≤10000;decide) (by change 10000+3010≤13953+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440:=by decide
  change 6*P1_7_1.nodeRows (bank382 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank382 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank382 u).shape=29974681586237440; omega, moment13953_3010,by change 13953<K1.p;decide⟩
theorem rank383 (u:ℕ) : P3_7_1.BankOK (bank383 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank383 u).shape (by change 2*3070≤10000;decide) (by change 10000+3070≤13953+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480:=by decide
  change 6*P1_7_1.nodeRows (bank383 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank383 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank383 u).shape=30428373265940480; omega, moment13953_3070,by change 13953<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks381To383

end Merged_Z6969Pack0626

-- merged module Z6969Pack0627
section Merged_Z6969Pack0627

set_option Elab.async false

-- Source: Research6969.PackedRanks384To386
set_option autoImplicit true
namespace Research6969.PackedRanks.PackedRanks384To386
open _root_.Research6969
open Research6966.HelperWindowMoments (Block packedBlock Checked grouped_from_blocks)
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem moment13954_3010 : P1_7_1.groupedPoleMoment 13954 3010 ≤ 1036364370066239 :=
  _root_.B2351.PoleAffine6970.certified 13954 3010 1036364370066239 (by decide) (by decide +kernel)

theorem moment13954_3070 : P1_7_1.groupedPoleMoment 13954 3070 ≤ 1052440252760428 :=
  _root_.B2351.PoleAffine6970.certified 13954 3070 1052440252760428 (by decide) (by decide +kernel)

theorem moment13955_3010 : P1_7_1.groupedPoleMoment 13955 3010 ≤ 1036603432174989 :=
  _root_.B2351.PoleAffine6970.certified 13955 3010 1036603432174989 (by decide) (by decide +kernel)

end Research6969.PackedRanks.PackedRanks384To386

namespace Research6969.PackedRanks.PackedRanks384To386
open _root_.Research6969
open Research6969.TransitionBanks
theorem rank384 (u:ℕ) : P3_7_1.BankOK (bank384 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank384 u).shape (by change 2*3010≤10000;decide) (by change 10000+3010≤13954+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440:=by decide
  change 6*P1_7_1.nodeRows (bank384 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank384 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank384 u).shape=29974681586237440; omega, moment13954_3010,by change 13954<K1.p;decide⟩
theorem rank385 (u:ℕ) : P3_7_1.BankOK (bank385 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank385 u).shape (by change 2*3070≤10000;decide) (by change 10000+3070≤13954+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070=6*30428373265940480:=by decide
  change 6*P1_7_1.nodeRows (bank385 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank385 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3070) 3070 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank385 u).shape=30428373265940480; omega, moment13954_3070,by change 13954<K1.p;decide⟩
theorem rank386 (u:ℕ) : P3_7_1.BankOK (bank386 u) := by
  have hn:=P1_7_1_2.six_nodeRows (bank386 u).shape (by change 2*3010≤10000;decide) (by change 10000+3010≤13955+1;decide)
  have plain:262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010=6*29974681586237440:=by decide
  change 6*P1_7_1.nodeRows (bank386 u).shape=_ at hn
  change 6*P1_7_1.nodeRows (bank386 u).shape=262144*P1_7_1_2.sixPerNode (10000-2*3010) 3010 at hn
  rw [plain] at hn
  exact ⟨by change P1_7_1.nodeRows (bank386 u).shape=29974681586237440; omega, moment13955_3010,by change 13955<K1.p;decide⟩
end Research6969.PackedRanks.PackedRanks384To386

end Merged_Z6969Pack0627

-- merged module Z6969Pack0628
section Merged_Z6969Pack0628

set_option Elab.async false













end Merged_Z6969Pack0628

-- merged module Z6969Pack0634
section Merged_Z6969Pack0634

set_option Elab.async false











-- Source: Research6969.TerminalLedger
section Z6969Source0831
set_option autoImplicit true
namespace Research6969.TerminalLedger
open _root_.Research6969

/-- Charge the two seed coordinates together. The narrower axis is also
bounded by the total seed degree, even when one of the net coefficients
is negative after applying the prefix credits. -/
theorem clipped_axes (c k v x cap narrow:ℤ) (nonneg:0≤k) (vx:x≤v)
    (vCap:v≤cap) (xCap:x≤narrow) (xn:0≤x):
    c*v+k*x ≤ max 0 c*cap + (max 0 (c+k)-max 0 c)*min narrow cap := by
  let base:=max 0 c
  let peak:=max 0 (c+k)
  have bb:0≤base:=le_max_left ..
  have p:base≤peak:=max_le_max_left _ (by omega)
  have off:=mul_le_mul_of_nonneg_right (le_max_right 0 c) (show 0≤v-x by omega)
  have on:=mul_le_mul_of_nonneg_right (le_max_right 0 (c+k)) xn
  have main:=mul_le_mul_of_nonneg_left vCap bb
  have side:=mul_le_mul_of_nonneg_left (le_min xCap (vx.trans vCap)) (sub_nonneg.mpr p)
  dsimp [base,peak] at main side
  linarith only [off,on,main,side]

theorem choose_degree (coefficient i lo hi : ℤ) (lower : lo ≤ i) (upper : i ≤ hi) :
    coefficient * i ≤ coefficient * (if 0 ≤ coefficient then hi else lo) := by
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left upper h
  · exact mul_le_mul_of_nonpos_left lower (le_of_not_ge h)

/-- One ledger for every ordinary native, affine, surface and rectangular
tariff. Its result charges only the excess over the actual terminal degrees
already paid by the prefix. -/
theorem split_cost (marks inside outside deg offDegree v w axis:ℤ)
    (gradeLo gradeHi seedMax narrowMax totalSeed:ℤ)
    (creditDegree creditSeed rawOff offTail constant ordinate seed axisRate:ℤ)
    (split:marks=inside+outside)
    (onFee:inside≤constant+ordinate*deg+seed*v+axisRate*axis)
    (offFee:outside≤rawOff*w+offTail)
    (bounds:gradeLo≤deg ∧ deg≤gradeHi ∧ v≤seedMax ∧ axis≤narrowMax ∧ axis≤v)
    (source:v+w≤totalSeed) (wn:0≤w) (xn:0≤axis) (dn:0≤offDegree)
    (ordNonneg:0≤creditDegree) (axisNonneg:0≤axisRate):
    let off:=max 0 (rawOff-creditSeed)
    let c:=seed-creditSeed-off
    marks-creditDegree*(deg+offDegree)-creditSeed*(v+w) ≤
      off*totalSeed+offTail+constant+
      (ordinate-creditDegree)*(if 0≤ordinate-creditDegree then gradeHi else gradeLo)+
      max 0 c*seedMax+(max 0 (c+axisRate)-max 0 c)*min narrowMax seedMax := by
  intro off c
  obtain ⟨dl,dh,vc,ac,av⟩:=bounds
  have offN:0≤off:=le_max_left ..
  have x1:=mul_le_mul_of_nonneg_right (le_max_right 0 (rawOff-creditSeed)) wn
  have x2:=mul_le_mul_of_nonneg_left source offN
  have y:=choose_degree (ordinate-creditDegree) deg gradeLo gradeHi dl dh
  have z:=clipped_axes c axisRate v axis seedMax narrowMax axisNonneg av vc ac xn
  have free:=mul_nonneg ordNonneg dn
  change (rawOff-creditSeed)*w≤off*w at x1
  dsimp only [c] at z ⊢
  linarith only [split,onFee,offFee,x1,x2,y,z,free]

end Research6969.TerminalLedger
end Z6969Source0831

-- Source: Research6969.GraphPartition
section Z6969Source0832
set_option autoImplicit true
namespace Research6969.GraphPartition
open _root_.Research6969
noncomputable section
open K1 (I K p)
open K1_14 (Jet Equation Seeds FX jetAt atX graphEval)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (mass Active)
open K1_14_3 (Surface SeedField Parent)
open _root_.Research6966 B2351.Research6966
open NearBook (owning outside ownerSources otherSources split_mass)
open PadeNativeQuotient (Native)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

abbrev On {u deleted} {M:P1.ModelAt 33911 u deleted} {Γ} (F:P1.FamilyAt 179662 M Γ)
    (q:Surface) (z:K):Prop:=∀ P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0

structure Split {u deleted} {M:P1.ModelAt 33911 u deleted} {Γ} (F:P1.FamilyAt 179662 M Γ)
    (T:Finset K) (S:Finset Surface) (G:Jet) where
  onEq:Equation
  offEq:Equation
  onLabels:Finset K
  offLabels:Finset K
  onProduct:JointProjection.Product (owning G S) onEq
  offProduct:JointProjection.Product (outside G S) offEq
  onSub:onLabels⊆T
  offSub:offLabels⊆T
  size:onLabels.card+offLabels.card=T.card
  onMarks:∀z∈onLabels,∃q∈owning G S,On F q z
  offMarks:∀z∈offLabels,∃q∈outside G S,On F q z

theorem exists_split {u deleted} {M:P1.ModelAt 33911 u deleted} {Γ} (F:P1.FamilyAt 179662 M Γ)
    (T:Finset K) (S:Finset Surface) (G:Jet) (geo:∀q∈S,Parent q) (cover:∀z∈T,∃q∈S,On F q z):
    Nonempty (Split F T S G) := by
  classical
  obtain ⟨a,pa⟩:=JointProjection.exists_product (owning G S) (fun q h=>geo q (mem_filter.mp h).1)
  obtain ⟨b,pb⟩:=JointProjection.exists_product (outside G S) (fun q h=>geo q (mem_filter.mp h).1)
  let owned:=T.filter fun z=>∃q∈owning G S,On F q z
  have sub:owned⊆T:=filter_subset _ _
  refine ⟨⟨a,b,owned,T\owned,pa,pb,sub,sdiff_subset,?_,fun z hz=>(mem_filter.mp hz).2,?_⟩⟩
  · rw [Nat.add_comm];exact card_sdiff_add_card_eq_card sub
  · intro z hz
    obtain ⟨present,off⟩:=mem_sdiff.mp hz
    obtain ⟨q,hq,mark⟩:=cover z present
    refine ⟨q,mem_filter.mpr ⟨hq,?_⟩,mark⟩
    intro hit
    exact off (mem_filter.mpr ⟨present,q,mem_filter.mpr ⟨hq,hit⟩,mark⟩)

theorem measured {u deleted} {M:P1.ModelAt 33911 u deleted} {Γ T S G} {F:P1.FamilyAt 179662 M Γ}
    (P:Split F T S G) (sources:Finset (Ideal Ambient)) (active:∀J∈sources,Active J)
    (origins:∀q∈S,∃J∈sources,q.asIdeal=J.comap toJet):
    P.onEq.natDegree+P.offEq.natDegree≤mass sources 0 ∧
      K1_14_4.seedDegree P.onEq+K1_14_4.seedDegree P.offEq≤mass sources 1 := by
  have geomA:=JointProjection.measures P.onProduct (ownerSources G sources)
    (fun Q h=>active Q (mem_filter.mp h).1) (by
      intro q h
      obtain ⟨Q,hQ,eq⟩:=origins q (mem_filter.mp h).1
      exact ⟨Q,mem_filter.mpr ⟨hQ,by have own: G∈q.asIdeal:=(mem_filter.mp h).2;rwa [eq] at own⟩,eq⟩)
  have geomB:=JointProjection.measures P.offProduct (otherSources G sources)
    (fun Q h=>active Q (mem_filter.mp h).1) (by
      intro q h
      obtain ⟨Q,hQ,eq⟩:=origins q (mem_filter.mp h).1
      exact ⟨Q,mem_filter.mpr ⟨hQ,by have off: G∉q.asIdeal:=(mem_filter.mp h).2;rwa [eq] at off⟩,eq⟩)
  exact ⟨(Nat.add_le_add geomA.1 geomB.1).trans_eq (split_mass ..),(Nat.add_le_add geomA.2 geomB.2).trans_eq (split_mass ..)⟩

theorem labels_root {u deleted} {M:P1.ModelAt 33911 u deleted} {Γ T S G} {F:P1.FamilyAt 179662 M Γ}
    (P:Split F T S G):
    (∀z∈P.onLabels,(P.onEq.map (graphEval (M.label z))).eval (atX (F.scalar z))=0) ∧
    (∀z∈P.offLabels,(P.offEq.map (graphEval (M.label z))).eval (atX (F.scalar z))=0) := by
  constructor
  · intro z hz
    obtain ⟨q,hq,on⟩:=P.onMarks z hz
    have src:=on (C P.onEq) (P.onProduct.vanishes hq)
    simpa [jetAt,Polynomial.eval_map] using src
  · intro z hz
    obtain ⟨q,hq,on⟩:=P.offMarks z hz
    have src:=on (C P.offEq) (P.offProduct.vanishes hq)
    simpa [jetAt,Polynomial.eval_map] using src

end
end Research6969.GraphPartition
end Z6969Source0832

end Merged_Z6969Pack0634

-- merged module Z6969Pack0635
section Merged_Z6969Pack0635

set_option Elab.async false

-- Source: Research6969.OwnedTariffs
section Z6969Source0833
set_option autoImplicit true
namespace Research6969.OwnedTariffs
open _root_.Research6969
noncomputable section
open K1 (K p)
open K1_14 (Equation atX jetAt)
open K1_14_3 (Surface SeedField)
open _root_.Research6966 B2351.Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open GraphPartition (Split)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500

variable {u del} {M:P1.ModelAt 33911 u del} {Γ T:Finset K} (F:P1.FamilyAt 179662 M Γ) (sub:T⊆Γ)
variable {parents:Finset Surface} {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive)
variable (S:Split F T parents N.poly)

theorem owners:NativeAffineRows.Owned F S.onLabels (NearBook.owning N.poly parents) N:=by
  intro z hz
  obtain ⟨q,hq,on⟩:=S.onMarks z hz
  exact ⟨q,hq,(mem_filter.mp hq).2,on⟩

include sub in
theorem marked {v w:ℕ} (high:M.overhead.toNat≤2733)
    (onGrade:S.onEq.natDegree<64) (offGrade:S.offEq.natDegree<64)
    (onSeed:K1_14_4.seedDegree S.onEq≤v) (offSeed:K1_14_4.seedDegree S.offEq≤w)
    (onChar:(2*S.onEq.natDegree-1)*v<p) (offChar:(2*S.offEq.natDegree-1)*w<p) :
    S.onLabels.card≤JointMarked.price S.onEq.natDegree v ∧
    S.offLabels.card≤JointMarked.price S.offEq.natDegree w :=
  ⟨JointMarked.owned_count F (S.onSub.trans sub) high _ S.onProduct.primitive S.onProduct.separable onGrade
     onSeed onChar (GraphPartition.labels_root S).1,
   JointMarked.owned_count F (S.offSub.trans sub) high _ S.offProduct.primitive S.offProduct.separable offGrade
     offSeed offChar (GraphPartition.labels_root S).2⟩

include sub gp
theorem nonlinear {d u v:ℕ} (large:2≤G.graphDegree) (up:0<u)
    (seed:∀j i,((N.poly.coeff j).coeff i).totalDegree≤u) (bound:K1_14_4.seedDegree S.onEq≤v)
    (small:(2*G.graphDegree-1)*u<p) (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179662) (tame:d<p) :
    S.onLabels.card≤(2*G.graphDegree-1)*((p+1)*u)+S.onEq.natDegree*JointRouted.seedWeight d u^2+
      2*v*JointRouted.seedWeight d u*JointRouted.ordWeight d (G.graphDegree-1) := by
  have fit:179662≤Fintype.card K1.I:=by rw [show Fintype.card K1.I=262144 from Fintype.card_fin (2^18)];decide
  have a:=NativeSurfaceCount.price_equation F (S.onSub.trans sub) S.onProduct.primitive.ne_zero N gp large up
    seed ((K1_14_4.seedDegree_le_iff ..).mp bound) small phys dp gap fit tame (by
      intro z hz;obtain ⟨q,_,owned,atQ⟩:=owners F N S z hz
      exact NativeGraphMarks.mark_law N gp owned atQ) (fun z hz=>by
        have root:=(GraphPartition.labels_root S).1 z hz
        simpa [evaluate,NativeSurfaceCount.label,K1_14.graphEval,Polynomial.eval_map] using root)
  exact NativeSurfaceCount.round_price a

theorem affine {d width:ℕ} (linear:G.graphDegree=1) (up:0<width)
    (seed:∀j i,((N.poly.coeff j).coeff i).totalDegree≤width) (small:width<p)
    (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179662) (tame:d<p) :
    S.onLabels.card≤p*width+(3*(d*width)^2*(262144-d)^3)/(179662-d)^3 := by
  apply NativeAffineTariff.price_floor F (S.onSub.trans sub) N gp linear width up _ small d phys tame dp gap
    (by decide) (owners F N S)
  intro j i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  rw [←Finsupp.degree_eq_weight_one]
  exact (MvPolynomial.le_totalDegree hm).trans (seed j i)

end
end Research6969.OwnedTariffs
end Z6969Source0833

-- Source: Research6969.GraphLedger
section Z6969Source0834
set_option autoImplicit true
namespace Research6969.GraphLedger
open _root_.Research6969
noncomputable section
open Finset Polynomial
open K1 (K p)
open K1_14 (Equation)
open K1_14_3 (Surface)
open JointLedger (Book coefficient)
open GraphPartition (Split)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

theorem coefficient_mono : Monotone coefficient := by
  intro i j ij
  unfold coefficient
  apply Nat.mul_le_mul_right
  exact Nat.sub_le_sub_right (Nat.add_le_add (B2351.Research6969.Near6969FactorPrice.rate_mono (max_le_max_left 3 ij))
    (Nat.mul_le_mul_left 2 ij)) _

theorem marked_fee {e n v grade:ℕ} (le:e≤n) (bound:e≤grade) (ge:3≤grade) :
    JointMarked.price e v≤(if n=0 then 0 else coefficient n)*v+grade^2 := by
  by_cases zero:e=0
  · simp [zero,JointMarked.price]
  · have npos:n≠0:=by omega
    rw [JointMarked.price,ite_eq_right zero,ite_eq_right npos,←Nat.mul_assoc]
    have tail:max 3 e-1≤grade:=(Nat.sub_le ..).trans (max_le ge bound)
    change coefficient e*v+(max 3 e-1)*e≤coefficient n*v+grade^2
    rw [pow_two]
    exact Nat.add_le_add (Nat.mul_le_mul_right v (coefficient_mono le)) (Nat.mul_le_mul tail bound)

structure Inputs (b:Book) (gradeCap offCap:ℕ) where
  onDegree:ℕ
  offDegree:ℕ
  onSeed:ℕ
  offSeed:ℕ
  axis:ℕ
  onMarks:ℕ
  offMarks:ℕ
  degreeCap:onDegree≤gradeCap
  offSmall:offDegree≤offCap
  offRoom:offDegree≤gradeCap
  seedCap:onSeed+offSeed≤b.seedMass
  axisCap:axis≤onSeed
  offCost:offMarks≤(if offCap=0 then 0 else coefficient offCap)*offSeed+gradeCap^2

/-- Construct the input to the price ledger from actual projected parents.
The filtered on-graph and off-graph sources partition their seed mass. -/
theorem inputs {u del} {M:P1.ModelAt 33911 u del} {Γ T:Finset K} {F:P1.FamilyAt 179662 M Γ}
    {A G} (S:Split F T A G) (sub:T⊆Γ) (hi:M.overhead.toNat≤2733)
    (book:Book) (gradeCap offCap:ℕ) (ge:3≤gradeCap)
    (J:Finset (Ideal K1_14_2.Ambient)) (active:∀q∈J,K1_14_2_2.Active q)
    (origins:∀q∈A,∃j∈J,q.asIdeal=j.comap K1_14_2.toJet)
    (deg:K1_14_2_2.mass J 0≤gradeCap) (seed:K1_14_2_2.mass J 1≤book.seedMass)
    (off:S.offEq.natDegree≤offCap) (small:offCap<64) (guard:(2*offCap-1)*book.seedMass<p)
    (j:Fin 2) :
    ∃ t:Inputs book gradeCap offCap,
      t.onDegree=S.onEq.natDegree ∧ t.offDegree=S.offEq.natDegree ∧
      t.onSeed=K1_14_4.seedDegree S.onEq ∧ t.offSeed=K1_14_4.seedDegree S.offEq ∧
      t.axis=KoalaRect.axisDegree S.onEq j ∧ t.onMarks=S.onLabels.card ∧ t.offMarks=S.offLabels.card := by
  obtain ⟨ds,ss⟩:=GraphPartition.measured S J active origins
  have mass:=ss.trans seed
  have g:=ds.trans deg
  have val:K1_14_4.seedDegree S.offEq≤book.seedMass:=by omega
  have actual:=JointMarked.owned_count F (S.offSub.trans sub) hi S.offEq S.offProduct.primitive S.offProduct.separable
    (off.trans_lt small) le_rfl ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 off) _) val).trans_lt guard)
    (GraphPartition.labels_root S).2
  have axis:=Research6966.NearBook.axis_total ((K1_14_4.seedDegree_le_iff S.onEq _).mp le_rfl) j
  exact ⟨⟨S.onEq.natDegree,S.offEq.natDegree,K1_14_4.seedDegree S.onEq,K1_14_4.seedDegree S.offEq,
    KoalaRect.axisDegree S.onEq j,S.onLabels.card,S.offLabels.card,by omega,off,by omega,mass,axis,
    actual.trans (marked_fee off (by omega) ge)⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def excess (b:Book) (gradeCap offCap:ℕ) (lo hi seedMax narrowMax:ℕ)
    (constant ordinate seed axisRate:ℤ) : ℤ :=
  let raw:ℤ:=((if offCap=0 then 0 else coefficient offCap):ℕ)
  let offNet:=max 0 (raw-b.seedCredit)
  let c:=seed-b.seedCredit-offNet
  offNet*b.seedMass+(gradeCap:ℤ)^2+constant+
    (ordinate-b.ordinateCredit)*(if 0≤ordinate-b.ordinateCredit then (hi:ℤ) else lo)+
    max 0 c*seedMax+(max 0 (c+axisRate)-max 0 c)*min (narrowMax:ℤ) seedMax

/-- The integer upper bound used by each terminal decision. The same
statement handles the two-axis case, including a negative net grade coefficient. -/
theorem bound {b:Book} {G off:ℕ} (t:Inputs b G off) (lo hi seedMax axisMax:ℕ)
    (constant ordinate seed axisRate:ℤ)
    (onFee:(t.onMarks:ℤ)≤constant+ordinate*t.onDegree+seed*t.onSeed+axisRate*t.axis)
    (lower:lo≤t.onDegree) (upper:t.onDegree≤hi) (seedLimit:t.onSeed≤seedMax) (axisLimit:t.axis≤axisMax)
    (nonneg:0≤axisRate) :
    (t.onMarks:ℤ)+t.offMarks-b.ordinateCredit*((t.onDegree:ℤ)+t.offDegree)-b.seedCredit*((t.onSeed:ℤ)+t.offSeed) ≤
      excess b G off lo hi seedMax axisMax constant ordinate seed axisRate := by
  let raw:ℕ:=if off=0 then 0 else coefficient off
  have oc:(t.offMarks:ℤ)≤(raw:ℤ)*t.offSeed+(G:ℤ)^2:=by exact_mod_cast t.offCost
  have value:=TerminalLedger.split_cost ((t.onMarks:ℤ)+t.offMarks) t.onMarks t.offMarks t.onDegree t.offDegree
    t.onSeed t.offSeed t.axis lo hi seedMax axisMax b.seedMass b.ordinateCredit b.seedCredit raw ((G:ℤ)^2)
    constant ordinate seed axisRate rfl onFee oc
    ⟨by exact_mod_cast lower,by exact_mod_cast upper,by exact_mod_cast seedLimit,by exact_mod_cast axisLimit,by exact_mod_cast t.axisCap⟩
    (by exact_mod_cast t.seedCap) (by positivity) (by positivity) (by positivity) (by positivity) nonneg
  simpa [excess,raw] using value

end
end Research6969.GraphLedger
end Z6969Source0834

-- Source: Research6969.OrdinaryLedger
section Z6969Source0835
set_option autoImplicit true
namespace Research6969.OrdinaryLedger
open _root_.Research6969
open JointLedger (Book)
open K1 (p)

def raw (off:ℕ):ℕ:=if off=0 then 0 else JointLedger.coefficient off
def due (m:Book) (gradeCap off minDegree maxOn maxSeed:ℕ) (whole:Bool) (fixed y seed:ℤ):ℤ:=
  let offNet:=max 0 ((raw off:ℤ)-m.seedCredit)
  let ord:ℤ:=if whole then 0 else m.ordinateCredit
  let full:ℤ:=if whole then (m.ordinateCredit:ℤ)*minDegree else 0
  (m.fee:ℤ)+2*(gradeCap:ℤ)^2+offNet*m.seedMass+fixed-full+
    (y-ord)*(if 0≤y-ord then (maxOn:ℤ) else ((minDegree-off:ℕ):ℤ))+
    max 0 (seed-m.seedCredit-offNet)*maxSeed

theorem counts (m:Book) (gradeCap off minDegree maxOn maxSeed:ℕ) (whole:Bool) (fixed y seed:ℤ)
    {total paid onMarks offMarks onDegree offDegree onSeed offSeed:ℕ}
    (coverage:total≤paid+(onMarks+offMarks)) (prefixBill:paid+m.ordinateCredit*(onDegree+offDegree)+
      m.seedCredit*(onSeed+offSeed)≤m.fee) (small:offDegree≤off) (large:minDegree≤onDegree+offDegree)
    (yCap:onDegree≤maxOn) (vCap:onSeed≤maxSeed) (seedBound:onSeed+offSeed≤m.seedMass)
    (onFee:(onMarks:ℤ)≤(gradeCap:ℤ)^2+fixed+y*onDegree+seed*onSeed)
    (offFee:(offMarks:ℤ)≤(raw off:ℤ)*offSeed+(gradeCap:ℤ)^2):
    (total:ℤ)≤due m gradeCap off minDegree maxOn maxSeed whole fixed y seed := by
  let ord:ℤ:=if whole then 0 else m.ordinateCredit
  let extra:ℤ:=if whole then (m.ordinateCredit:ℤ)*minDegree else 0
  have paid':(paid:ℤ)+ord*((onDegree:ℤ)+offDegree)+m.seedCredit*((onSeed:ℤ)+offSeed)+extra ≤m.fee:=by
    have p:(paid:ℤ)+m.ordinateCredit*((onDegree:ℤ)+offDegree)+m.seedCredit*((onSeed:ℤ)+offSeed)≤m.fee:=by exact_mod_cast prefixBill
    cases whole with
    | false=>simpa [ord,extra] using p
    | true=>
      have h:(m.ordinateCredit:ℤ)*minDegree≤m.ordinateCredit*((onDegree:ℤ)+offDegree):=by exact_mod_cast Nat.mul_le_mul_left m.ordinateCredit large
      simp only [ord,extra,ite_true,zero_mul,add_zero]
      linarith
  have ordN:0≤ord:=by cases whole <;> simp [ord]
  have low:minDegree-off≤onDegree:=by omega
  have z:=TerminalLedger.split_cost ((onMarks:ℤ)+offMarks) onMarks offMarks onDegree offDegree
    onSeed offSeed 0 (minDegree-off:ℕ) maxOn maxSeed 0 m.seedMass ord m.seedCredit (raw off) ((gradeCap:ℤ)^2)
    ((gradeCap:ℤ)^2+fixed) y seed 0 rfl (by simpa using onFee) offFee
    ⟨by exact_mod_cast low,by exact_mod_cast yCap,by exact_mod_cast vCap,le_rfl,by positivity⟩
    (by exact_mod_cast seedBound) (by positivity) (by decide) (by positivity) ordN (by decide)
  simp only [add_zero,sub_self,zero_mul,add_zero] at z
  have total':(total:ℤ)≤paid+((onMarks:ℤ)+offMarks):=by exact_mod_cast coverage
  unfold due
  change (total:ℤ)≤_+_+_+fixed-extra+(y-ord)*(if 0≤y-ord then (maxOn:ℤ) else ((minDegree-off:ℕ):ℤ))+_
  linarith only [paid',z,total']

end Research6969.OrdinaryLedger
end Z6969Source0835

-- Source: Research6969.OffFirst
section Z6969Source0836
set_option autoImplicit true
namespace Research6969.OffFirst
open _root_.Research6969
noncomputable section
open K1 (K p)
open K1_14 (Jet Equation Seeds SeedBound FX graphEval atX jetAt)
open K1_14_3 (Surface Parent SeedField ProjectedProduct)
open _root_.Research6966 B2351.Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open Finset Polynomial
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

/-- The non-native word tariffs are valid on the exclusive quotient because
a label that is not a root of the global off-graph polynomial has an actual
on-graph parent. Counting the entire specialized off factor first also gives
the exact seed credit of the original full projection. -/
structure Parts {u del} {M:P1.ModelAt 33911 u del} {Γ} (F:P1.FamilyAt 179662 M Γ) (T:Finset K)
    (parents:Finset Surface) (G:Jet) (f H J:Equation) where
  onEq:Equation
  offLabels:Finset K
  onLabels:Finset K
  full_eq:f=J*onEq
  divides:onEq∣H
  nz:onEq≠0
  primitive:onEq.IsPrimitive
  separable:(onEq.map (algebraMap Seeds SeedField)).Separable
  degree:J.natDegree+onEq.natDegree=f.natDegree
  seed:K1_14_4.seedDegree J+K1_14_4.seedDegree onEq=K1_14_4.seedDegree f
  onSub:onLabels⊆T
  offSub:offLabels⊆T
  partition:onLabels.card+offLabels.card=T.card
  onRoots:∀z∈onLabels,(onEq.map (graphEval (M.label z))).eval (atX (F.scalar z))=0
  offRoots:∀z∈offLabels,(J.map (graphEval (M.label z))).eval (atX (F.scalar z))=0
  onSurface:∀z∈onLabels,∃q∈NearBook.owning G parents,GraphPartition.On F q z

theorem parts {u del} {M:P1.ModelAt 33911 u del} {Γ} (F:P1.FamilyAt 179662 M Γ) {T:Finset K}
    (parents:Finset Surface) (G:Jet) {f H J:Equation} (full:JointProjection.Product parents f)
    (on:JointProjection.Product (NearBook.owning G parents) H) (off:JointProjection.Product (NearBook.outside G parents) J)
    (marks:∀z∈T,∃q∈parents,GraphPartition.On F q z) : Nonempty (Parts F T parents G f H J) := by
  classical
  have union:NearBook.outside G parents∪NearBook.owning G parents=parents:=by
    ext q;simp only [NearBook.outside,NearBook.owning,mem_union,mem_filter];tauto
  obtain ⟨Q,eq,dvd,nz,deg,sep⟩:=JointProjection.exclusive off on (union ▸ full)
  let val (z:K):Equation→+*FX:=eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z))
  let B:=T.filter (fun z=>val z J=0)
  let A:=T\B
  have cap:B⊆T:=filter_subset _ _
  have aSub:A⊆T:=sdiff_subset
  have miss z (hz:z∈A):val z J≠0:=fun hit=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨aSub hz,hit⟩)
  have from_mark z (q:Surface) (atQ:GraphPartition.On F q z) (s:Equation) (mem:C s∈q.asIdeal): val z s=0:=by
    simpa only [jetAt,Polynomial.eval₂_C,Polynomial.coe_eval₂RingHom,val] using atQ _ mem
  have root z (hz:z∈A): val z Q=0:=by
    obtain ⟨q,hq,atQ⟩:=marks z (aSub hz)
    have h:=from_mark z q atQ f (full.vanishes hq)
    rw [eq,map_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (miss z hz)
  have read (z) (q:Equation):val z q=(q.map (graphEval (M.label z))).eval (atX (F.scalar z)):=by simp [val,Polynomial.eval_map]
  refine ⟨⟨Q,B,A,eq,dvd,nz,(JointProjection.remainder on dvd).1,sep,deg,?_,aSub,cap,card_sdiff_add_card_eq_card cap,
    fun z hz=>(read z Q).symm.trans (root z hz),fun z hz=>(read z J).symm.trans (mem_filter.mp hz).2,?_⟩⟩
  · rw [eq,K1_14_4.seedDegree_mul off.primitive.ne_zero nz]
  · intro z hz
    obtain ⟨q,hq,atQ⟩:=marks z (aSub hz)
    by_cases owner:G∈q.asIdeal
    · exact ⟨q,mem_filter.mpr ⟨hq,owner⟩,atQ⟩
    · exact (miss z hz (from_mark z q atQ J (off.vanishes (mem_filter.mpr ⟨hq,owner⟩)))).elim

end
end Research6969.OffFirst
end Z6969Source0836

-- Source: Research6969.EmbeddingDegree
section Z6969Source0837
set_option autoImplicit true
namespace Research6969.EmbeddingDegree
open _root_.Research6969
noncomputable section
open MvPolynomial Filter
open scoped BigOperators Topology

/-- The degree of all of one ordinate and two seeds in the fixed bidegree embedding. -/
theorem ambient {F:Type*} [Field F] {a b:ℕ} (ha:0<a) (hb:0<b) :
    affineDegree (RingHom.ker (bidegreeMap (Fin 2) F a b)) ≤ (3*a*b^2 : ℕ) := by
  let I:=RingHom.ker (bidegreeMap (Fin 2) F a b)
  have dim : (affineHilbertPolynomial I).natDegree=3 := by
    simpa [I,Nat.card_eq_fintype_card] using
      (natDegree_affineHilbertPolynomial_ker_bidegreeMap (σ:=Fin 2) (k:=F) ha hb)
  let c₃ : ℚ := (a:ℚ)*b^2/2
  let c₂ : ℚ := (3*(a:ℚ)*b+b^2)/2
  let c₁ : ℚ := (2*(a:ℚ)+3*b)/2
  let P : Polynomial ℚ := Polynomial.monomial 3 c₃ + Polynomial.monomial 2 c₂ +
    Polynomial.monomial 1 c₁ + 1
  have pd : P.natDegree≤3 := by
    dsimp [P]
    compute_degree
  have coeff : P.coeff 3=c₃ := by
    simp [P,Polynomial.coeff_one]
  have size (N:ℕ) : affineHilbertFunction I N≤(a*N+1)*(b*N+2).choose 2 := by
    rw [show I=(⊥:Ideal (MvPolynomial (Option (Fin 2)) F)).comap (bidegreeMap (Fin 2) F a b) from
      RingHom.ker_eq_comap_bot _]
    apply (affineHilbertFunction_comap_bidegreeMap_le _ a b N).trans
    apply (Submodule.finrank_map_le _ _).trans
    simpa only [finrank_restrictBidegree,Nat.card_eq_fintype_card,Fintype.card_fin] using
      (le_rfl : Module.finrank F (restrictBidegree (Fin 2) F (a*N) (b*N))≤_)
  have evaluated (N:ℕ) : P.eval (N:ℚ)=((a*N+1)*(b*N+2).choose 2:ℕ) := by
    have bin:=Nat.choose_succ_right_eq (b*N+2) 1
    rw [Nat.choose_one_right,show b*N+2-1=b*N+1 from by omega] at bin
    have castBin : (2:ℚ)*((b*N+2).choose 2:ℕ)=((b*N:ℕ)+1:ℚ)*((b*N:ℕ)+2:ℚ) := by
      exact_mod_cast (show 2*(b*N+2).choose 2=(b*N+1)*(b*N+2) by nlinarith only [bin])
    simp only [P,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    dsimp [c₁,c₂,c₃]
    push_cast at castBin ⊢
    linear_combination -((a:ℚ)*N+1)/2*castBin
  have bound:=affineDegree_le_of_eventually_affineHilbertFunction_le dim pd
    (Filter.Eventually.of_forall (fun N=>by rw [evaluated];exact_mod_cast size N))
  rw [coeff] at bound
  calc _ ≤ (Nat.factorial 3:ℚ)*c₃ := bound
    _ = _ := by dsimp [c₃];norm_num;push_cast;ring

end
end Research6969.EmbeddingDegree
end Z6969Source0837

-- Source: Research6969.AmbientWords
section Z6969Source0838
set_option autoImplicit true
namespace Research6969.AmbientWords
open _root_.Research6969
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open _root_.Research6966.NonlinearMarkRows (Eqn evaluate)
open _root_.Research6966.NonlinearMarkDegrees (cap)
open MarkedAdaptive (Coordinates price)
open MvPolynomial Finset
open scoped Classical Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds
set_option maxRecDepth 6000

/-- The unrestricted regular-word price in the same fixed embedding used on individual surfaces. -/
theorem count {r u d a:ℕ} (rp:1≤r) (up:0<u) (dp:0<d) (gap:d<a) (possible:a≤Fintype.card I) (tame:d<p)
    (A B:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:cap (fun _=>1) u A) (bz:cap (fun _=>1) u B)
    (W:Finset (Coordinates r u)) (words:Coordinates r u→Polynomial K)
    (params:Coordinates r u→Fin 2→FX) (recv:I→K)
    (original:∀ x∈W,x=monomialPoint (bidegreeExponents (Fin 2) r u)
      (OdeEmbedding.point (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (fixed:∀ x∈W,∀ j,Differential.deriv (params x j)=0)
    (law:∀ x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative =
      evaluate (params x) (atX (words x)) B)
    (regular:∀ x∈W,evaluate (params x) (atX (words x)) A≠0)
    (enough:∀ x∈W,a≤(univ.filter (fun i=>(words x).eval (node i)=recv i)).card) :
    (W.card:ℚ)≤((3*r*u^2:ℕ):ℚ)*price (Fintype.card I) d a^3 := by
  classical
  let M:=bidegreeMap (Fin 2) FX r u
  let Q:=RingHom.ker M
  have prime:Q.IsPrime:=RingHom.ker_isPrime M
  have dim:(affineHilbertPolynomial Q).natDegree=3:=by
    simpa [Q,M,Nat.card_eq_fintype_card] using
      (natDegree_affineHilbertPolynomial_ker_bidegreeMap (k:=FX) (σ:=Fin 2) rp up)
  have tests:=MarkedAdaptive.supplies_tests rp dp gap tame A B ay byDeg az bz W words params recv original
    distinct degree fixed law regular enough
  have nz:1≤price (Fintype.card I) d a:=by
    rw [price,le_div_iff₀ (by exact_mod_cast dp.trans gap : (0:ℚ)<a),one_mul]
    exact_mod_cast (show a≤2*Fintype.card I*d from possible.trans
      ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans (Nat.le_mul_of_pos_right _ dp)))
  have on (x) (hx:x∈W):x∈zeroLocus FX Q:=by
    intro f hf
    rw [original x hx,aeval_monomialPoint,←bidegreeMap_eq_monomialMap r u]
    change M f=0 at hf
    rw [hf,map_zero]
  have result:=AdaptiveIncidence.prime_count W nz tests Q W (fun _ h=>h) on
  rw [dim] at result
  exact result.trans (mul_le_mul_of_nonneg_right (EmbeddingDegree.ambient rp up)
    (pow_nonneg (zero_le_one.trans nz) _))

end
end Research6969.AmbientWords
end Z6969Source0838

-- Source: Research6969.NativeAmbient
section Z6969Source0839
set_option autoImplicit true
namespace Research6969.NativeAmbient
open _root_.Research6969
noncomputable section
open K1 (K I p)
open K1_14 (FX L Jet Equation atX seedEmbedding)
open K1_14_3 (SeedField)
open _root_.Research6966 B2351.Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open NonlinearMarkDegrees (cap)
open NativeSurfaceCount (label label_fixed)
open MarkedAdaptive (Coordinates price)
open Finset Polynomial
open scoped Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxHeartbeats 1100000
set_option maxRecDepth 9500

private theorem total_cap {u:ℕ} {Q:Equation} (bound:∀i,(Q.coeff i).totalDegree≤u):cap (fun _=>1) u Q:=by
  intro i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  rw [←Finsupp.degree_eq_weight_one]
  exact (MvPolynomial.le_totalDegree hm).trans (bound i)

theorem regular {a₀ : P1.Words} {deleted : Finset I} {maxHeight agreement d U:ℕ}
    {M:P1.ModelAt maxHeight a₀ deleted} {Γ T:Finset K} (F:P1.FamilyAt agreement M Γ)
    (sub:T⊆Γ)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree) (up:0<U)
    (hU:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (physical:(131071:ℤ)+M.overhead≤d) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (ode:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (regular:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0) :
    (T.card:ℚ) ≤ ((3*(G.graphDegree-1)*U^2:ℕ):ℚ)*price (Fintype.card I) d agreement^3 := by
  classical
  let r:=G.graphDegree-1
  have rp:1≤r:=by dsimp [r];omega
  have li : Function.Injective M.label := fun x y same=>sub_left_injective (b:=M.shift) same
  let encode (z:K):Coordinates r U:=MvPolynomial.monomialPoint
    (MvPolynomial.bidegreeExponents (Fin 2) r U) (OdeEmbedding.point (label (M.label z)) (atX (F.scalar z)))
  have inject : Function.Injective encode := by
    intro z y same
    have eq:=MvPolynomial.monomialPoint_injective (fun i=>MvPolynomial.single_mem_bidegreeExponents rp up i)
      (show encode z=encode y from same)
    exact li (seedEmbedding.injective (congrFun eq (some 0)))
  let W:=T.image encode
  let back:=Function.invFun encode
  have inverse (z:K):back (encode z)=z:=Function.leftInverse_invFun inject z
  have membership {x} (hx:x∈W) : back x∈T ∧ encode (back x)=x := by
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
    rw [inverse]
    exact ⟨hz,rfl⟩
  have fam {x} (hx:x∈W):back x∈Γ:=sub ((membership hx).1)
  obtain ⟨dy,ny⟩:=NativeGraphMarks.equation_degrees N gp
  have hdeg {x} (hx:x∈W) : (F.scalar (back x)).natDegree≤d := by
    rcases (F.mark _ (fam hx)).scalar_degree with zero|bnd
    · simp [zero]
    · change ((F.scalar (back x)).natDegree:ℤ)≤131071+M.overhead at bnd
      omega
  have counted:=AmbientWords.count rp up dp gap possible tame (den N) (rhs N) dy
    (ny.trans (by dsimp [r];omega)) (total_cap (hU 1)) (total_cap (fun i=>by
      simpa [rhs,coeff_neg] using hU 0 i))
    W (fun x=>F.scalar (back x)) (fun x=>label (M.label (back x))) M.word
    (fun _ hx=>(membership hx).2.symm) (by
      intro x hx y hy eq
      have same:=F.distinct (fam hx) (fam hy) eq
      exact (membership hx).2.symm.trans ((congrArg encode same).trans (membership hy).2))
    (fun _ hx=>hdeg hx) (fun _ _=>label_fixed _)
    (fun _ hx=>ode _ ((membership hx).1)) (fun _ hx=>regular _ (membership hx).1)
    (by
      intro x hx
      let mark:=F.mark _ (fam hx)
      refine mark.bad.agreement.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,mark.scalar_hits i hi⟩)
  rwa [show W.card=T.card from card_image_of_injective _ inject] at counted


theorem round {t r u d:ℕ} (bound:(t:ℚ)≤((3*r*u^2:ℕ):ℚ)*price (Fintype.card I) d 179662^3) :
    t≤3*JointRouted.ordWeight d r*JointRouted.seedWeight d u^2:=by
  let R:=price (Fintype.card I) d 179662
  have z:0≤R:=by unfold R price;positivity
  have xs:R*u≤(JointRouted.seedWeight d u:ℚ):=by
    unfold JointRouted.seedWeight;push_cast
    have cp:=Nat.le_ceil (R*u);linarith
  have ys:R*r≤(JointRouted.ordWeight d r:ℚ):=by
    unfold JointRouted.ordWeight
    let extra:ℚ:=((Fintype.card I-d:ℕ):ℚ)/(179662-d:ℕ)
    have en:0≤extra:=by dsimp [extra];positivity
    have cp:=Nat.le_ceil (R*r+extra)
    push_cast
    linarith
  have squared: (R*u)^2≤(JointRouted.seedWeight d u:ℚ)^2:=by
    rw [pow_two,pow_two];exact mul_le_mul xs xs (by positivity) (by positivity)
  have prod:=mul_le_mul ys squared (sq_nonneg _) (Nat.cast_nonneg _)
  have cmp:(t:ℚ)≤(3:ℚ)*JointRouted.ordWeight d r*(JointRouted.seedWeight d u:ℚ)^2:=by
    push_cast at bound
    change (t:ℚ)≤3*(r:ℚ)*u^2*R^3 at bound
    linarith only [bound,prod]
  exact_mod_cast cmp

end
end Research6969.NativeAmbient
end Z6969Source0839

-- Source: Research6969.BoxEmbedding
section Z6969Source0840
set_option autoImplicit true
namespace Research6969.BoxEmbedding
open _root_.Research6969
noncomputable section
open Finset MvPolynomial Module
open scoped BigOperators Pointwise
open _root_.Research6966.WordSurfaceInterpolation (rect in_rect rectangle_dimension)
variable {F σ:Type*} [Field F] [Fintype σ] [DecidableEq σ]

def exps (w:σ→ℕ) : Set (σ→₀ℕ) := {m|∀ i,m i≤w i}
instance (w:σ→ℕ) : Finite (exps w) :=
  Finite.of_injective (fun m:exps w=>fun i:σ=>(⟨m.val i,Nat.lt_succ_of_le (m.property i)⟩:Fin (w i+1)))
  (by intro a b h;apply Subtype.ext;ext i;exact congrArg Fin.val (congrFun h i))

theorem singles {w:σ→ℕ} (positive:∀ i,0<w i) (i:σ) : Finsupp.single i 1∈exps w := by
  intro j
  by_cases eq:i=j
  · subst j;simp only [Finsupp.single_eq_same];exact Nat.succ_le_of_lt (positive i)
  · simp [eq]

private theorem lift_monomial (w:σ→ℕ) (m:σ→₀ℕ) (k:ℕ) (fits:∀ i,m i≤w i*k) :
    ∃ q:MvPolynomial (exps w) F, q.totalDegree≤k ∧ monomialMap F (exps w) q=monomial m 1 := by
  classical
  induction k generalizing m with
  | zero =>
    have zero:m=0:=by ext i;simpa using fits i
    exact ⟨1,by simp,by simp [zero]⟩
  | succ k ih =>
    let first:σ→₀ℕ:=Finsupp.equivFunOnFinite.symm (fun j=>min (m j) (w j))
    have small : ∀ i,(m-first) i≤w i*k := by
      intro i
      have h:=fits i
      rw [Nat.mul_succ] at h
      change m i-min (m i) (w i)≤_
      omega
    obtain ⟨q,hq,img⟩:=ih (m-first) small
    let j:exps w:=⟨first,fun i=>min_le_right (m i) (w i)⟩
    have split : first+(m-first)=m := by
      ext i;change min (m i) (w i)+(m i-min (m i) (w i))=m i;omega
    refine ⟨MvPolynomial.X j*q,(totalDegree_mul _ _).trans ?_,?_⟩
    · rw [totalDegree_X];omega
    · rw [map_mul,img,monomialMap_X,monomial_mul_monomial,one_mul]
      exact congrArg (fun v=>monomial v (1:F)) split

theorem exists_lift (w:σ→ℕ) (k:ℕ) (f:MvPolynomial σ F)
    (bounds:∀ j,f.degreeOf j≤w j*k) :
    ∃ q:MvPolynomial (exps w) F, q.totalDegree≤k ∧ monomialMap F (exps w) q=f := by
  classical
  have get (m:f.support) := lift_monomial (F:=F) w m.val k
    (fun i=> (MvPolynomial.degreeOf_le_iff.mp (bounds i)) _ m.property)
  choose q deg im using get
  refine ⟨∑ m:f.support,C (f.coeff m.val)*q m,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add];exact deg i)
  · simp only [map_sum,map_mul,monomialMap,aeval_C,algebraMap_eq] at im ⊢
    simp_rw [im,C_mul_monomial,mul_one]
    rw [Finset.sum_coe_sort f.support (fun m=>monomial m (f.coeff m))]
    exact f.support_sum_monomial_coeff

private theorem axes_nsmul (w:σ→ℕ) (k:ℕ) {m:σ→₀ℕ} (hm:m∈k • exps w) :
    ∀ j,m j≤w j*k := by
  induction k generalizing m with
  | zero =>
    have eq:m=0:=by simpa using hm
    simp [eq]
  | succ k ih =>
    rw [succ_nsmul] at hm
    obtain ⟨u,hu,v,hv,rfl⟩:=Set.mem_add.mp hm
    intro j
    rw [Finsupp.add_apply,Nat.mul_succ]
    exact Nat.add_le_add (ih hu j) (hv j)

def imageRect (J:Ideal (MvPolynomial σ F)) (w:σ→ℕ) :=
  (rect σ F w).map (Ideal.Quotient.mkₐ F J).toLinearMap

instance (J:Ideal (MvPolynomial σ F)) (w:σ→ℕ) : Module.Finite F (imageRect J w) := by
  unfold imageRect
  infer_instance

theorem hilbert_le (J:Ideal (MvPolynomial σ F)) (w:σ→ℕ) (k:ℕ) :
    affineHilbertFunction (J.comap (monomialMap F (exps w))) k ≤ finrank F (imageRect J (fun j=>w j*k)) := by
  let g:=Ideal.quotientMapₐ J (monomialMap F (exps w)) le_rfl
  let L : quotientDegreeLE (J.comap (monomialMap F (exps w))) k →ₗ[F] imageRect J (fun j=>w j*k) :=
    (g.toLinearMap.domRestrict _).codRestrict _ (fun x=>by
      obtain ⟨q,deg,eq⟩:=mem_quotientDegreeLE.mp x.property
      rw [LinearMap.domRestrict_apply,AlgHom.toLinearMap_apply,←eq]
      refine ⟨monomialMap F (exps w) q,?_,rfl⟩
      apply in_rect.mpr
      intro j
      apply degreeOf_le_iff.mpr
      intro e he
      have h:=monomialMap_mem_restrictSupport_nsmul (R:=F) (S:=exps w)
        (show 0∈exps w from fun _=>Nat.zero_le _) deg
      exact axes_nsmul w k (h he) j)
  exact LinearMap.finrank_le_finrank_of_injective (f:=L)
    (fun x y h=>Subtype.ext (Ideal.quotientMap_injective (congrArg Subtype.val h)))

theorem box_difference (H:MvPolynomial σ F) (hn:H≠0) (v cap:σ→ℕ)
    (bounds:∀ j,H.degreeOf j≤v j) (room:∀ j,v j≤cap j) :
    finrank F (imageRect (Ideal.span {H}) cap) + ∏ j,(cap j-v j+1) ≤ ∏ j,(cap j+1) := by
  let V:=rect σ F cap
  let U:=rect σ F (fun j=>cap j-v j)
  let p:V→ₗ[F](MvPolynomial σ F ⧸ Ideal.span {H}):=(Ideal.Quotient.mkₐ F _).toLinearMap.domRestrict V
  let mul:U→ₗ[F]V:=((LinearMap.mulLeft F H).domRestrict U).codRestrict V (fun x=>by
    apply in_rect.mpr
    intro j
    exact (degreeOf_mul_le j H x.val).trans ((Nat.add_le_add (bounds j)
      (in_rect.mp x.property j)).trans (by have:=room j;omega)))
  have inject:Function.Injective mul:=fun x y eq=>Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val eq))
  have subset:mul.range≤p.ker:=by
    rintro x ⟨q,rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have rank:=p.finrank_range_add_finrank_ker
  have lower:finrank F U ≤finrank F p.ker:=(LinearMap.finrank_range_of_inj inject).symm.trans_le (Submodule.finrank_mono subset)
  have equal:p.range=imageRect (Ideal.span {H}) cap:=LinearMap.range_domRestrict ..
  rw [equal] at rank
  simp only [U,V,rectangle_dimension] at lower rank
  omega

end
end Research6969.BoxEmbedding
end Z6969Source0840

-- Source: Research6969.EmbeddedCount
section Z6969Source0841
set_option autoImplicit true
namespace Research6969.EmbeddedCount
open _root_.Research6969
noncomputable section
open MvPolynomial Finset
open scoped BigOperators Classical
variable {F σ τ ι:Type*} [Field F] [Finite σ] [Finite τ]

/-- The dimension induction on all components of a projected hypersurface. -/
theorem hypersurface (φ:MvPolynomial σ F →ₐ[F] MvPolynomial τ F) (onto:Function.Surjective φ)
    (h:MvPolynomial τ F) (nz:h≠0) {d:ℕ} (arity:Nat.card τ=d+1)
    {D R:ℚ} (bound:affineDegree ((Ideal.span {h}).comap φ)≤D) (one:1≤R)
    (W:Finset (σ→F)) (tests:AdaptiveIncidence.Tests (ι:=ι) W R)
    (on:∀ x∈W,x∈zeroLocus F ((Ideal.span {h}).comap φ)) :
    (W.card:ℚ)≤D*R^d := by
  classical
  let J:Ideal (MvPolynomial τ F):=Ideal.span {h}
  let K:=J.comap φ
  by_cases ht:J=⊤
  · have empty:W=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hx':x∈zeroLocus F K:=on x hx
      have zero:=hx' (1:MvPolynomial σ F) (by simp [K,ht])
      simpa using zero
    rw [empty,card_empty,Nat.cast_zero]
    exact mul_nonneg ((affineDegree_nonneg _).trans bound) (pow_nonneg (zero_le_one.trans one) d)
  have dim:(affineHilbertPolynomial K).natDegree=d := by
    have t:=natDegree_affineHilbertPolynomial_comap_span_singleton_add_one_of_surjective φ onto nz ht
    change (affineHilbertPolynomial K).natDegree+1=Nat.card τ at t
    omega
  have full:=sum_affineDegree_minimalPrimes_comap_span_singleton_le_of_surjective φ onto h
  apply card_le_mul_pow_of_forall_mem_zeroLocus K.minimalPrimesFinset
    (fun Q hQ => (natDegree_affineHilbertPolynomial_le_of_le (Ideal.mem_minimalPrimesFinset.mp hQ).le).trans_eq dim)
    (full.trans bound) one W
  · intro x hx
    obtain ⟨Q,hQ,yes⟩:=exists_retainedMinimalPrime_of_mem_zeroLocus K 1 x (on x hx) (by simp)
    exact ⟨Q,Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,yes⟩
  · intro Q hQ
    have : Q.IsPrime:=(Ideal.mem_minimalPrimesFinset.mp hQ).isPrime
    rw [K1_11.ncard_inter_filter]
    exact AdaptiveIncidence.prime_count W one tests Q _ (filter_subset _ _) (fun _ hx=>(mem_filter.mp hx).2)

end
end Research6969.EmbeddedCount
end Z6969Source0841

-- Source: Research6969.OneSeed
section Z6969Source0842
set_option autoImplicit true
namespace Research6969.OneSeed
open _root_.Research6969
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open _root_.Research6966 B2351.Research6966 _root_.Research6966.NonlinearMarkRows _root_.Research6966.NonlinearMarkDegrees
open MvPolynomial Finset
open scoped BigOperators Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

private theorem degree_one (m:Fin 1→₀ℕ) : m.degree=m 0 := by
  change m.sum (fun _ n=>n)=m 0
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_one]

def widths (r u:ℕ) (v:Option (Fin 1)):=v.elim r (fun _=>u)

private theorem exponents (r u:ℕ) :
    BoxEmbedding.exps (widths r u)=bidegreeExponents (Fin 1) r u := by
  ext m
  rw [mem_bidegreeExponents,degree_one]
  constructor
  · intro h
    exact ⟨h none,h (some 0)⟩
  · rintro ⟨hy,hs⟩ i
    cases i with
    | none=>exact hy
    | some i=>fin_cases i;exact hs

private theorem lift (r u k:ℕ) (H:MvPolynomial (Option (Fin 1)) FX)
    (fits:H∈restrictBidegree (Fin 1) FX (r*k) (u*k)) :
    ∃ Q:MvPolynomial (bidegreeExponents (Fin 1) r u) FX,
    Q.totalDegree≤k ∧ monomialMap FX (bidegreeExponents (Fin 1) r u) Q=H := by
  rw [←exponents]
  apply BoxEmbedding.exists_lift
  intro i
  apply degreeOf_le_iff.mpr
  intro m hm
  have ⟨a,b⟩:=mem_restrictBidegree.mp fits m hm
  rw [degree_one] at b
  cases i with
  | none=>exact a
  | some i=>fin_cases i;exact b

abbrev Coordinates (r u:ℕ):=bidegreeExponents (Fin 1) r u→FX

theorem tests {r u d a:ℕ} (rp:0<r) (dp:0<d) (gap:d<a) (tame:d<p)
    (A B:Eqn (Fin 1) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:cap (fun _=>1) u A) (bz:cap (fun _=>1) u B)
    (W:Finset (Coordinates r u)) (words:Coordinates r u→Polynomial K)
    (params:Coordinates r u→Fin 1→FX) (received:I→K)
    (original:∀x∈W,x=monomialPoint (bidegreeExponents (Fin 1) r u) (OdeEmbedding.point (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀x∈W,(words x).natDegree≤d)
    (fixed:∀x∈W,∀j,Differential.deriv (params x j)=0)
    (law:∀x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative=evaluate (params x) (atX (words x)) B)
    (regular:∀x∈W,evaluate (params x) (atX (words x)) A≠0)
    (enough:∀x∈W,a≤(univ.filter fun i=>(words x).eval (node i)=received i).card) :
    AdaptiveIncidence.Tests (ι:=I) W (MarkedAdaptive.price (Fintype.card I) d a) := by
  apply MarkedAdaptive.supplies_from_nodes dp gap W words received distinct degree enough
  intro sites t short td i
  obtain ⟨Q,ord,axes,detect⟩:=ShortenedOdeRows.exists_test sites received d t short (td.trans_lt tame) rp A B ay byDeg i
  have hy:(2*t-1)*r+1≤r*max 1 (2*t):=by
    cases t with
    | zero=>simpa using (show 1≤r by omega)
    | succ t=>
      rw [max_eq_right (by omega:1≤2*(t+1)),Nat.mul_comm r]
      calc _ ≤ (2*(t+1)-1)*r+r := by omega
           _ = _ := by rw [←Nat.succ_mul];exact congrArg (fun n=>n*r) (by omega)
  have hu:(2*t-1)*u≤u*max 1 (2*t):=
    (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (le_max_right 1 (2*t)))).trans_eq (Nat.mul_comm ..)
  obtain ⟨cut,fee,eq⟩:=lift r u (max 1 (2*t)) (OdeEmbedding.poly Q)
    (mem_restrictBidegree_mono (OdeEmbedding.poly_bound ord (axes _ _ az bz)) hy hu)
  refine ⟨cut,fee,?_⟩
  intro x hx common
  conv_lhs => rw [original x hx,aeval_monomialPoint,eq,OdeEmbedding.evaluate_poly]
  exact detect _ _ (fixed x hx) (degree x hx) common (law x hx) (regular x hx)

theorem curve {r u g v:ℕ} (rp:0<r) (up:0<u) (H:Eqn (Fin 1) FX) (hn:H≠0)
    (hy:H.natDegree≤g) (hz:cap (fun _=>1) v H)
    (W:Finset (Coordinates r u)) (ys:Coordinates r u→FX) (seeds:Coordinates r u→Fin 1→FX)
    (original:∀x∈W,x=monomialPoint (bidegreeExponents (Fin 1) r u) (OdeEmbedding.point (seeds x) (ys x)))
    (zero:∀x∈W,evaluate (seeds x) (ys x) H=0) {R:ℚ} (one:1≤R) (cuts:AdaptiveIncidence.Tests (ι:=I) W R) :
    (W.card:ℚ)≤((g*u+r*v:ℕ):ℚ)*R := by
  let h:=OdeEmbedding.poly H
  have nz:h≠0:=fun eq=>hn ((optionEquivLeft FX (Fin 1)).symm.injective (by simpa [h,OdeEmbedding.poly] using eq))
  have fee:=affineDegree_comap_bidegreeMap_span_singleton_le rp up nz (OdeEmbedding.poly_bound hy hz)
  have total:=EmbeddedCount.hypersurface (bidegreeMap (Fin 1) FX r u) (bidegreeMap_surjective rp up) h nz
    (by simp [Nat.card_eq_fintype_card]:Nat.card (Option (Fin 1))=1+1) fee one W cuts (by
      intro x hx f hf
      rw [original x hx,aeval_monomialPoint,←bidegreeMap_eq_monomialMap r u]
      have owned : Ideal.span {h}≤RingHom.ker (aeval (R:=FX) (OdeEmbedding.point (seeds x) (ys x))) :=
        (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ((OdeEmbedding.evaluate_poly H ..).trans (zero x hx)))
      exact RingHom.mem_ker.mp (owned hf))
  simpa [Nat.card_eq_fintype_card,Nat.mul_comm v r] using total


/-- The complete one-seed plane pays two incidences per unit of the two
Taylor degrees. This also covers a surface depending on the discarded seed. -/
theorem ambient_degree {r u:ℕ} (rp:0<r) (up:0<u) :
    affineDegree (RingHom.ker (bidegreeMap (Fin 1) FX r u))≤((2*r*u:ℕ):ℚ) := by
  let J:=RingHom.ker (bidegreeMap (Fin 1) FX r u)
  have dim:(affineHilbertPolynomial J).natDegree=2:=by
    simpa [J,Nat.card_eq_fintype_card] using (natDegree_affineHilbertPolynomial_ker_bidegreeMap (σ:=Fin 1) (k:=FX) rp up)
  let c:ℚ:=(r:ℚ)*u
  let P:Polynomial ℚ:=Polynomial.monomial 2 c+Polynomial.monomial 1 ((r:ℚ)+u)+1
  have pd:P.natDegree≤2:=by dsimp [P];compute_degree
  have pc:P.coeff 2=c:=by simp [P,Polynomial.coeff_one]
  have size (N:ℕ):affineHilbertFunction J N≤(r*N+1)*(u*N+1):=by
    rw [show J=(⊥:Ideal (MvPolynomial (Option (Fin 1)) FX)).comap (bidegreeMap (Fin 1) FX r u) from rfl]
    apply (affineHilbertFunction_comap_bidegreeMap_le _ _ _ _).trans
    apply (Submodule.finrank_map_le _ _).trans
    simp [finrank_restrictBidegree,Nat.card_eq_fintype_card]
  have evaluated (N:ℕ):P.eval (N:ℚ)=(((r*N+1)*(u*N+1):ℕ):ℚ):=by
    simp only [P,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_one]
    dsimp [c]
    push_cast
    ring
  have bound:=affineDegree_le_of_eventually_affineHilbertFunction_le dim pd
    (Filter.Eventually.of_forall (fun N=>by rw [evaluated];exact_mod_cast size N))
  rw [pc] at bound
  simpa [c,Nat.factorial,mul_assoc] using bound

theorem plane {r u:ℕ} (rp:0<r) (up:0<u) (W:Finset (Coordinates r u))
    (ys:Coordinates r u→FX) (seeds:Coordinates r u→Fin 1→FX)
    (original:∀x∈W,x=monomialPoint (bidegreeExponents (Fin 1) r u) (OdeEmbedding.point (seeds x) (ys x)))
    {R:ℚ} (one:1≤R) (cuts:AdaptiveIncidence.Tests (ι:=I) W R) :
    (W.card:ℚ)≤((2*r*u:ℕ):ℚ)*R^2 := by
  let J:=RingHom.ker (bidegreeMap (Fin 1) FX r u)
  have on (x) (hx:x∈W):x∈zeroLocus FX J:=by
    intro f hf
    rw [original x hx,aeval_monomialPoint,←bidegreeMap_eq_monomialMap r u,RingHom.mem_ker.mp hf,map_zero]
  have dim:(affineHilbertPolynomial J).natDegree=2:=by
    simpa [J,Nat.card_eq_fintype_card] using (natDegree_affineHilbertPolynomial_ker_bidegreeMap (σ:=Fin 1) (k:=FX) rp up)
  have : J.IsPrime:=RingHom.ker_isPrime _
  have total:=AdaptiveIncidence.prime_count W one cuts J W (fun _ x=>x) on
  rw [dim] at total
  exact total.trans (mul_le_mul_of_nonneg_right (ambient_degree rp up) (sq_nonneg _))

end
end Research6969.OneSeed
end Z6969Source0842

-- Source: Research6969.OneSeedSpecialization
section Z6969Source0843
set_option autoImplicit true
namespace Research6969.OneSeed
open _root_.Research6969
noncomputable section
open K1 (K I p)
open K1_14 (FX atX)
open _root_.Research6966.NonlinearMarkRows (Eqn evaluate)
open _root_.Research6966.NonlinearMarkDegrees (cap)
open MvPolynomial Finset
open scoped Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

def fold (P:Eqn (Fin 2) FX):Eqn (Fin 1) FX :=
  P.map (MvPolynomial.rename (fun _:Fin 2=>(0:Fin 1))).toRingHom

def supportedOn (j:Fin 2) (P:Eqn (Fin 2) FX):Prop :=
  ∀ n k, k≠j → (P.coeff n).degreeOf k=0

theorem restored (j:Fin 2) (P:Eqn (Fin 2) FX) (support:supportedOn j P) :
    (fold P).map (MvPolynomial.rename (fun _:Fin 1=>j)).toRingHom=P := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map,fold,Polynomial.coeff_map]
  let f: MvPolynomial (Fin 2) FX →+* MvPolynomial (Fin 2) FX :=
    (MvPolynomial.rename (fun _:Fin 1=>j)).toRingHom.comp (MvPolynomial.rename (fun _:Fin 2=>(0:Fin 1))).toRingHom
  change f (P.coeff n)=(RingHom.id _) (P.coeff n)
  apply MvPolynomial.hom_congr_vars (p₁:=P.coeff n) (p₂:=P.coeff n) (by ext c;simp [f]) _ rfl
  intro k hk _
  have same:k=j:=by
    by_contra ne
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hk) (support n k ne)
  subst k
  simp [f]

theorem eval_fold (j:Fin 2) (P:Eqn (Fin 2) FX) (support:supportedOn j P) (z:Fin 2→FX) (y:FX) :
    evaluate (fun _:Fin 1=>z j) y (fold P)=evaluate z y P := by
  conv_rhs=>rw [←restored j P support]
  change _=Polynomial.eval₂ _ y (Polynomial.map _ _)
  rw [Polynomial.eval₂_map]
  have maps:(MvPolynomial.eval z).comp (MvPolynomial.rename (fun _:Fin 1=>j)).toRingHom =
      MvPolynomial.eval (fun _:Fin 1=>z j):=by ext <;>simp
  rw [maps]
  rfl

theorem fold_cap {j:Fin 2} {P:Eqn (Fin 2) FX} {u:ℕ} (support:supportedOn j P)
    (active:∀n,(P.coeff n).degreeOf j≤u) : cap (fun _=>1) u (fold P) := by
  intro n
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  have bd:(P.coeff n).totalDegree≤u:=by
    apply Finset.sup_le
    intro v hv
    have other (k:Fin 2) (ne:k≠j) : v k=0:=
      Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_le_iff.mp (le_of_eq (support n k ne))) _ hv)
    have one: v.degree=v j:=by
      change v.sum (fun _ n=>n)=v j
      rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two]
      fin_cases j
      · simp [other 1 (by decide)]
      · simp [other 0 (by decide)]
    change v.degree≤u
    rw [one]
    exact MvPolynomial.degreeOf_le_iff.mp (active n) _ hv
  have all:((fold P).coeff n).totalDegree≤u:=by
    rw [fold,Polynomial.coeff_map]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans bd
  have v:= (MvPolynomial.le_totalDegree hm).trans all
  simpa [Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum] using v

theorem fold_ne {j:Fin 2} {P:Eqn (Fin 2) FX} (support:supportedOn j P) (hn:P≠0) : fold P≠0 := by
  intro eq
  exact hn ((restored j P support).symm.trans (by rw [eq,Polynomial.map_zero]))

end
end Research6969.OneSeed
end Z6969Source0843

-- Source: Research6969.OneSeedNative
section Z6969Source0844
set_option autoImplicit true
namespace Research6969.OneSeed
open _root_.Research6969
noncomputable section
open K1 (K I p)
open K1_14 (FX atX)
open _root_.Research6966.NonlinearMarkRows (Eqn evaluate)
open _root_.Research6966.NonlinearMarkDegrees (cap)
open MvPolynomial Finset
open scoped Differential Classical BigOperators
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds
set_option maxHeartbeats 1200000

/-- A genuine marked word is encoded using only its ordinate and the
single seed coordinate present in its differential equation. -/
theorem native_at {u₀:P1.Words} {del:Finset I} {height a d r U g v:ℕ}
    {M:P1.ModelAt height u₀ del} {Γ T:Finset K} (F:P1.FamilyAt a M Γ) (subset:T⊆Γ)
    (param:K→Fin 2→FX) (fixed:∀ z i,Differential.deriv (param z i)=0)
    (j:Fin 2) (rp:0<r) (up:0<U) (dp:0<d) (gap:d<a) (possible:a≤Fintype.card I) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (sa:supportedOn j A) (sb:supportedOn j B)
    (az:∀i,(A.coeff i).degreeOf j≤U) (bz:∀i,(B.coeff i).degreeOf j≤U)
    (hn:H≠0) (hy:H.natDegree≤g) (hz:∀i,(H.coeff i).degreeOf j≤v)
    (degree:∀ z∈T,(F.scalar z).natDegree≤d)
    (law:∀ z∈T,evaluate (param z) (atX (F.scalar z)) A * atX (F.scalar z).derivative=
      evaluate (param z) (atX (F.scalar z)) B)
    (regular:∀ z∈T,evaluate (param z) (atX (F.scalar z)) A≠0)
    (surface:∀ z∈T,evaluate (param z) (atX (F.scalar z)) H=0) :
    let R:=MarkedAdaptive.price (Fintype.card I) d a
    (T.card:ℚ) ≤ if supportedOn j H then ((g*U+r*v:ℕ):ℚ)*R else ((2*r*U:ℕ):ℚ)*R^2 := by
  classical
  let val (z:K):Fin 1→FX:=fun _=>param z j
  let encode (z:K):Coordinates r U:=monomialPoint (bidegreeExponents (Fin 1) r U) (OdeEmbedding.point (val z) (atX (F.scalar z)))
  have inj:Set.InjOn encode (T:Set K):=by
    intro x hx y hy eq
    have h:=monomialPoint_injective (fun i=>single_mem_bidegreeExponents rp up i) (show encode x=encode y from eq)
    exact F.distinct (subset hx) (subset hy) (K1_14_3.scalar_atX_injective (congrFun h none))
  let W:=T.image encode
  let back (x:Coordinates r U):K:=if h:x∈W then Classical.choose (mem_image.mp h) else 0
  have recover (x) (hx:x∈W):back x∈T ∧ encode (back x)=x:=by
    dsimp [back]
    rw [dif_pos hx]
    exact Classical.choose_spec (mem_image.mp hx)
  let words (x:Coordinates r U) := F.scalar (back x)
  let params (x:Coordinates r U):=val (back x)
  have original x (hx:x∈W):
      x=monomialPoint (bidegreeExponents (Fin 1) r U) (OdeEmbedding.point (params x) (atX (words x))) :=
    (recover x hx).2.symm
  have cuts:=tests rp dp gap tame (fold A) (fold B) (Polynomial.natDegree_map_le.trans ay)
    (Polynomial.natDegree_map_le.trans byDeg) (fold_cap sa az) (fold_cap sb bz) W words params M.word original
    (by intro x hx y hy eq
        have eq':back x=back y:=F.distinct (subset (recover x hx).1) (subset (recover y hy).1) eq
        exact (recover x hx).2.symm.trans ((congrArg encode eq').trans (recover y hy).2))
    (fun x hx=>degree _ (recover x hx).1)
    (fun _ _ _=>fixed _ _) (by
      intro x hx
      have e:=law _ (recover x hx).1
      rw [←eval_fold j A sa,←eval_fold j B sb] at e
      exact e) (by
      intro x hx
      have e:=regular _ (recover x hx).1
      rw [←eval_fold j A sa] at e
      exact e) (by
      intro x hx
      let mark:=F.mark _ (subset (recover x hx).1)
      refine mark.bad.agreement.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,mark.scalar_hits i hi⟩)
  have one:1≤MarkedAdaptive.price (Fintype.card I) d a:=by
    rw [MarkedAdaptive.price,le_div_iff₀ (by exact_mod_cast dp.trans gap : (0:ℚ)<a),one_mul]
    exact_mod_cast (show a≤2*Fintype.card I*d from possible.trans
      ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans (Nat.le_mul_of_pos_right _ dp)))
  rw [←show W.card=T.card from card_image_of_injOn inj]
  split_ifs with sh
  · apply curve rp up (fold H) (fold_ne sh hn) (Polynomial.natDegree_map_le.trans hy) (fold_cap sh hz)
      W (fun x=>atX (words x)) params original _ one cuts
    intro x hx
    have e:=surface _ (recover x hx).1
    rw [←eval_fold j H sh] at e
    exact e
  · exact plane rp up W (fun x=>atX (words x)) params original one cuts

theorem native {u₀:P1.Words} {del:Finset I} {height a d r U g v:ℕ}
    {M:P1.ModelAt height u₀ del} {Γ T:Finset K} (F:P1.FamilyAt a M Γ) (subset:T⊆Γ)
    (j:Fin 2) (rp:0<r) (up:0<U) (dp:0<d) (gap:d<a) (possible:a≤Fintype.card I) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (sa:supportedOn j A) (sb:supportedOn j B)
    (az:∀i,(A.coeff i).degreeOf j≤U) (bz:∀i,(B.coeff i).degreeOf j≤U)
    (hn:H≠0) (hy:H.natDegree≤g) (hz:∀i,(H.coeff i).degreeOf j≤v)
    (degree:∀ z∈T,(F.scalar z).natDegree≤d)
    (law:∀ z∈T,evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) A * atX (F.scalar z).derivative=
      evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) B)
    (regular:∀ z∈T,evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) A≠0)
    (surface:∀ z∈T,evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) H=0) :
    let R:=MarkedAdaptive.price (Fintype.card I) d a
    (T.card:ℚ) ≤ if supportedOn j H then ((g*U+r*v:ℕ):ℚ)*R else ((2*r*U:ℕ):ℚ)*R^2 :=
  native_at F subset (fun z=>NativeSurfaceCount.label (M.label z)) (fun z=>NativeSurfaceCount.label_fixed _) j
    rp up dp gap possible tame A B H ay byDeg sa sb az bz hn hy hz degree law regular surface

end
end Research6969.OneSeed
end Z6969Source0844

end Merged_Z6969Pack0635

-- merged module Z6969Pack0636
section Merged_Z6969Pack0636

set_option Elab.async false

-- Source: Research6969.ZeroSeeds
section Z6969Source0845
set_option autoImplicit true
namespace Research6969.ZeroSeeds
open _root_.Research6969
noncomputable section
open K1 (I K p)
open K1_14 (FX atX)
open OneSeed
open _root_.Research6966.NonlinearMarkRows (Eqn evaluate)
open Finset MvPolynomial
open scoped Classical Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500

def coefficients (P:Eqn (Fin 2) FX):Polynomial FX:=P.map (eval (fun _=>0))

theorem source_eq (P:Eqn (Fin 2) FX) (empty:∀i,(P.coeff i).totalDegree=0) :
    (coefficients P).map MvPolynomial.C=P := by
  apply Polynomial.ext
  intro n
  rw [Polynomial.coeff_map,coefficients,Polynomial.coeff_map]
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (empty n),MvPolynomial.eval_C]

theorem read (P:Eqn (Fin 2) FX) (empty:∀i,(P.coeff i).totalDegree=0) (z:Fin 2→FX) (y:FX) :
    evaluate z y P=(coefficients P).eval y := by
  conv_lhs=>rw [←source_eq P empty]
  change Polynomial.eval₂ _ y ((coefficients P).map _)=_
  rw [Polynomial.eval₂_map]
  have h:(MvPolynomial.eval z).comp (MvPolynomial.C:FX→+*MvPolynomial (Fin 2) FX) = RingHom.id _:=by ext;simp
  rw [h,Polynomial.eval₂_id]

private theorem supported (P:Eqn (Fin 2) FX) (empty:∀i,(P.coeff i).totalDegree=0) (j:Fin 2):supportedOn j P := by
  intro n k _
  exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_le_totalDegree _ _).trans_eq (empty n))

/-- When the differential equation has no seed, every regular word lies
on the dummy zero-seed line. Its point count costs only the ordinate degree. -/
theorem line {u del} {M:P1.ModelAt 33911 u del} {Γ T:Finset K} (F:P1.FamilyAt 179662 M Γ) (sub:T⊆Γ)
    {r d:ℕ} (rp:0<r) (dp:0<d) (gap:d<179662) (tame:d<p)
    (A B:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:∀i,(A.coeff i).totalDegree=0) (bz:∀i,(B.coeff i).totalDegree=0)
    (degree:∀z∈T,(F.scalar z).natDegree≤d)
    (laws:∀z∈T,let ev:=evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z))
      (ev A*atX (F.scalar z).derivative=ev B) ∧ ev A≠0) :
    (T.card:ℚ)≤(r:ℚ)*MarkedAdaptive.price (Fintype.card I) d 179662 := by
  let H:Eqn (Fin 2) FX:=Polynomial.C (MvPolynomial.X 0)
  have hm:supportedOn 0 H:=by
    intro n k hk
    cases n with
    | zero=>simp [H,MvPolynomial.degreeOf_X,Ne.symm hk,hk]
    | succ n=>simp [H]
  have hv (i:ℕ):(H.coeff i).degreeOf 0≤1:=by
    cases i <;>simp [H,MvPolynomial.degreeOf_X]
  have size:179662≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
  have pair (z) (hz:z∈T):
      evaluate (fun _=>0) (atX (F.scalar z)) A * atX (F.scalar z).derivative =
        evaluate (fun _=>0) (atX (F.scalar z)) B ∧ evaluate (fun _=>0) (atX (F.scalar z)) A≠0:=by
    simpa only [read A az,read B bz] using laws z hz
  have bound:=OneSeed.native_at F sub (fun _ _=>0) (fun _ _=>map_zero _) 0 rp (by decide : 0<1)
    dp gap size tame A B H ay byDeg (supported A az 0) (supported B bz 0)
    (fun i=>((MvPolynomial.degreeOf_le_totalDegree _ _).trans_eq (az i)).trans (by decide:0≤1))
    (fun i=>((MvPolynomial.degreeOf_le_totalDegree _ _).trans_eq (bz i)).trans (by decide:0≤1))
    (show H≠0 by simp [H]) (show H.natDegree≤0 by simp [H]) hv degree
    (fun z hz=>(pair z hz).1) (fun z hz=>(pair z hz).2)
    (fun z _=>by simp [H,evaluate])
  simpa [hm] using bound

/-- A seed-independent retained equation has at most its degree many
distinct marked words, regardless of the number of labels. -/
theorem roots {u del} {M:P1.ModelAt 33911 u del} {Γ T:Finset K} (F:P1.FamilyAt 179662 M Γ)
    (sub:T⊆Γ) (H:Eqn (Fin 2) FX) (hn:H≠0) (empty:∀i,(H.coeff i).totalDegree=0)
    (hits:∀z∈T,evaluate (NativeSurfaceCount.label (M.label z)) (atX (F.scalar z)) H=0) : T.card≤H.natDegree:=by
  classical
  have nz:coefficients H≠0:=fun zero=>hn ((source_eq H empty).symm.trans (by rw [zero,Polynomial.map_zero]))
  have inject:Set.InjOn (fun z=>atX (F.scalar z)) (T:Set K):=
    K1_14_3.scalar_atX_injective.comp_injOn (F.distinct.mono sub)
  rw [←card_image_of_injOn inject]
  apply (Polynomial.card_le_degree_of_subset_roots (p:=coefficients H) ?_).trans Polynomial.natDegree_map_le
  rintro x hx
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
  exact (Polynomial.mem_roots nz).mpr ((read H empty _ _).symm.trans (hits z hz))

end
end Research6969.ZeroSeeds
end Z6969Source0845

-- Source: Research6969.NodeBudget
section Z6969Source0846
set_option autoImplicit true
namespace Research6969.NodeBudget
open _root_.Research6969
open K1 (K I p)
open K1_14 (Jet L jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open _root_.Research6966 B2351.Research6966
open Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

abbrev A:ℕ:=179662
abbrev n:ℕ:=262144
def num (d u:ℕ):ℕ:=(n-A)*((2*d-1)*u)+(A-d)
def linePrice (d u:ℕ):ℕ:=num d u^2/(A-d)^2
def singular (u:ℕ):ℕ:=3*(u+p*u)
def votes (h w:ℕ):ℕ:=A-(w-(131071-h-1))

theorem line_mono {x y u:ℕ} (le:x≤y) (gap:y<A) : linePrice x u≤linePrice y u:=by
  have small:0<A-y:=by omega
  have db:A-y≤A-x:=Nat.sub_le_sub_left le _
  have big:0<A-x:=small.trans_le db
  have coeff:(n-A)*((2*x-1)*u)≤(n-A)*((2*y-1)*u):=Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 le) 1))
  have frac:num x u*(A-y)≤num y u*(A-x):=by
    have l:=Nat.mul_le_mul coeff db
    unfold num;rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm (A-x) (A-y)]
    exact Nat.add_le_add_right l _
  have sq:=Nat.pow_le_pow_left frac 2
  rw [Nat.mul_pow,Nat.mul_pow] at sq
  have div:linePrice x u*(A-x)^2≤(num x u)^2:=Nat.div_mul_le_self ..
  apply (Nat.le_div_iff_mul_le (pow_pos small _)).mpr
  apply Nat.le_of_mul_le_mul_right (c:=(A-x)^2) _ (pow_pos big _)
  calc (linePrice x u*(A-y)^2)*(A-x)^2=(linePrice x u*(A-x)^2)*(A-y)^2:=by ring
       _≤num x u^2*(A-y)^2:=Nat.mul_le_mul_right _ div
       _≤_:=sq

def Valid (last u cutoff fee:ℕ):Prop:=
  0<votes last (cutoff-1) ∧ singular u≤fee ∧ n*linePrice (131071+last) u≤(fee-singular u)*votes last (cutoff-1)

instance (last u cutoff fee:ℕ):Decidable (Valid last u cutoff fee):=by unfold Valid;infer_instance

theorem from_votes {last h u cutoff fee count wt:ℕ} (hi:h≤last) (legal:131071+last<A)
    (below:wt<cutoff) (ok:Valid last u cutoff fee)
    (bound:count*votes h wt≤singular u*votes h wt+n*linePrice (131071+h) u) : count≤fee:=by
  obtain ⟨vp,safe,price⟩:=ok
  have fit:votes last (cutoff-1)≤votes h wt:=by unfold votes;omega
  have per:=line_mono (u:=u) (Nat.add_le_add_left hi 131071) legal
  have rhs:n*linePrice (131071+h) u≤(fee-singular u)*votes h wt:=
    (Nat.mul_le_mul_left n per).trans (price.trans (Nat.mul_le_mul_left _ fit))
  apply Nat.le_of_mul_le_mul_right (c:=votes h wt) _ (vp.trans_le fit)
  exact bound.trans ((Nat.add_le_add_left rhs _).trans_eq (by rw [←Nat.add_mul,Nat.add_sub_of_le safe]))

theorem family {u del} {M:P1.ModelAt 33911 u del} {Γ T:Finset K} (F:P1.FamilyAt A M Γ) (sub:T⊆Γ)
    {h last width cutoff fee:ℕ} (hEq:h=M.overhead.toNat) (hp:0<h) (hi:h≤last) (lastFit:last≤2733)
    {D:PoleData h} {Crt:CRTLift D} {G:Jet} (phys:HelperPhysicalModel.Model Crt G) (prime:Prime G)
    (slope:G.natDegree=1) (quad:K1_14_2_2_2_1.jetDegree G=2) (char:3*width<p)
    (cap:∀j i,((G.coeff j).coeff i).totalDegree≤width)
    (nodes:∀ i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)) (belongs:∀z∈T,jetAt G (M.label z) (F.scalar z)=0)
    (low:RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw<cutoff) (ok:Valid last width cutoff fee): T.card≤fee:=by
  have hl:h≤131070:=by omega
  have primeCap:131071+h<p:=by change 131071+h<2130706433;omega
  have lastA:131071+last<A:=by change 131071+last<179662;omega
  have physical:131071+M.overhead≤(131071+h:ℕ):=by omega
  have priced:=PhysicalHelperTariff.price F sub hp hl phys prime slope quad width (131071+h) cap char
    physical le_rfl primeCap (by omega) nodes res belongs
  rw [show Fintype.card I=n from Fintype.card_fin (2^18)] at priced
  exact from_votes hi lastA low ok priced

end Research6969.NodeBudget
end Z6969Source0846

-- Source: Research6969.WordRates
section Z6969Source0847
set_option autoImplicit true
namespace Research6969.WordRates
open _root_.Research6969
noncomputable section
open K1 (K I p)
open K1_14 (FX Equation Jet atX jetAt)
open K1_14_3 (SeedField)
open _root_.Research6966 B2351.Research6966
open _root_.Research6966.NativeGraphExceptional (den rhs)
open _root_.Research6966.NonlinearMarkRows (evaluate)
open NativeSurfaceCount (label)
open Finset Polynomial
open scoped Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 9500
set_option maxHeartbeats 1600000

variable {u del} {M:P1.ModelAt 33911 u del} {Γ T:Finset K} (F:P1.FamilyAt 179662 M Γ)
variable {G:Pade.Row SeedField} (N:Research6966.PadeNativeQuotient.Native G)

abbrev ev (z:K):Equation→+*FX:=evaluate (label (M.label z)) (atX (F.scalar z))
def regular (z:K):Prop:=ev F z (den N)≠0
def law (z:K):Prop:=ev F z (den N)*atX (F.scalar z).derivative=ev F z (rhs N)

theorem good (gp:G.primitive) {width:ℕ} (cap:∀j i,((N.poly.coeff j).coeff i).totalDegree≤width)
    (char:(2*G.graphDegree-1)*width<p) (laws:∀z∈T,law F N z) :
    ∃S:Finset K,S⊆T ∧ (∀z∈S,regular F N z) ∧ T.card≤(2*G.graphDegree-1)*((p+1)*width)+S.card:=by
  classical
  let bad:=T.filter (fun z=>ev F z (den N)=0)
  have id:Function.Injective M.label:=fun _ _ e=>sub_left_inj.mp e
  have charge:=NativeGraphExceptional.singular_count N gp (fun _=>width)
    (fun j i z=>(MvPolynomial.degreeOf_le_totalDegree ..).trans (cap j i)) char bad _ id.injOn
    (fun z=>atX (F.scalar z)) (fun z h=>(mem_filter.mp h).2) (by
      intro z hz;have e:=laws z (mem_filter.mp hz).1
      change ev F z (den N)*atX (F.scalar z).derivative=ev F z (rhs N) at e
      rw [(mem_filter.mp hz).2,zero_mul] at e;exact e.symm)
  have badBound:bad.card≤(2*G.graphDegree-1)*((p+1)*width):=by
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_comm width] using charge
  have club:(T\bad).card+bad.card=T.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
  exact ⟨T\bad,sdiff_subset,fun z hz zero=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,zero⟩),by omega⟩

private theorem degree {d:ℕ} (phys:131071+M.overhead≤(d:ℤ)) (sub:T⊆Γ) {z:K} (hz:z∈T):(F.scalar z).natDegree≤d:=by
  rcases (F.mark z (sub hz)).scalar_degree with zero|bound
  · simp [zero]
  · change ((F.scalar z).natDegree:ℤ)≤131071+M.overhead at bound;omega

theorem constant_regular {d:ℕ} (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    (empty:∀j i,((N.poly.coeff j).coeff i).totalDegree≤0) (sub:T⊆Γ) (phys:131071+M.overhead≤(d:ℤ))
    (dp:0<d) (gap:d<179662) (tame:d<p) (laws:∀z∈T,law F N z) (reg:∀z∈T,regular F N z) :
    T.card≤JointRouted.ordWeight d (G.graphDegree-1):=by
  obtain ⟨ord,rh⟩:=NativeGraphMarks.equation_degrees N gp
  have raw:=ZeroSeeds.line F sub (by omega:0<G.graphDegree-1) dp gap tame (den N) (rhs N) ord
    (rh.trans (by omega)) (fun i=>Nat.eq_zero_of_le_zero (empty 1 i))
    (fun i=>by simpa only [rhs,coeff_neg,MvPolynomial.totalDegree_neg] using Nat.eq_zero_of_le_zero (empty 0 i))
    (fun _ hz=>degree F phys sub hz) (fun z hz=>⟨laws z hz,reg z hz⟩)
  let R:=MarkedAdaptive.price (Fintype.card I) d 179662
  have ceil:=Nat.le_ceil (R*(G.graphDegree-1:ℕ)+((Fintype.card I-d:ℕ):ℚ)/(179662-d:ℕ))
  have extra:(0:ℚ)≤((Fintype.card I-d:ℕ):ℚ)/(179662-d:ℕ):=by positivity
  have bound:(T.card:ℚ)≤(JointRouted.ordWeight d (G.graphDegree-1):ℚ):=by
    change (T.card:ℚ)≤((G.graphDegree-1:ℕ):ℚ)*R at raw
    unfold JointRouted.ordWeight
    change (T.card:ℚ)≤((⌈R*(G.graphDegree-1:ℕ)+((Fintype.card I-d:ℕ):ℚ)/(179662-d:ℕ)⌉₊+4:ℕ):ℚ)
    push_cast;linarith
  exact_mod_cast bound

theorem ambient {d width:ℕ} (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    (cap:∀j i,((N.poly.coeff j).coeff i).totalDegree≤width) (char:(2*G.graphDegree-1)*width<p)
    (sub:T⊆Γ) (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179662) (tame:d<p)
    (laws:∀z∈T,law F N z) :
    T.card≤(2*G.graphDegree-1)*((p+1)*width)+3*JointRouted.ordWeight d (G.graphDegree-1)*JointRouted.seedWeight d width^2:=by
  obtain ⟨S,part,good,split⟩:=good F N gp cap char laws
  apply split.trans
  apply Nat.add_le_add_left
  by_cases zero:width=0
  · subst width
    have word:=constant_regular F N gp nonlinear cap (part.trans sub) phys dp gap tame
      (fun z hz=>laws z (part hz)) good
    rw [show JointRouted.seedWeight d 0=4 by simp [JointRouted.seedWeight]]
    exact word.trans ((Nat.le_mul_of_pos_left _ (by decide:0<3)).trans (Nat.le_mul_of_pos_right _ (by decide:0<4^2)))
  · have fit:179662≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
    exact NativeAmbient.round (NativeAmbient.regular F (part.trans sub) N gp nonlinear (Nat.pos_of_ne_zero zero)
      cap phys dp gap fit tame (fun z hz=>laws z (part hz)) good)

theorem on_surface {d width:ℕ} (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    (cap:∀j i,((N.poly.coeff j).coeff i).totalDegree≤width) (char:(2*G.graphDegree-1)*width<p)
    (sub:T⊆Γ) (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179662) (tame:d<p)
    {H:Equation} (hn:H≠0) (laws:∀z∈T,law F N z) (roots:∀z∈T,ev F z H=0) :
    T.card≤(2*G.graphDegree-1)*((p+1)*width)+H.natDegree*JointRouted.seedWeight d width^2+
      2*K1_14_4.seedDegree H*JointRouted.seedWeight d width*JointRouted.ordWeight d (G.graphDegree-1) := by
  by_cases zero:width=0
  · subst width
    rw [Nat.mul_zero,Nat.mul_zero,Nat.zero_add,show JointRouted.seedWeight d 0=4 by simp [JointRouted.seedWeight]]
    by_cases s0:K1_14_4.seedDegree H=0
    · have m:=ZeroSeeds.roots F sub H hn (fun i=>Nat.eq_zero_of_le_zero ((K1_14_4.seedDegree_le_iff ..).mp s0.le i)) roots
      simp only [s0,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
      exact m.trans (Nat.le_mul_of_pos_right _ (by decide))
    · obtain ⟨S,part,reg,split⟩:=good F N gp cap char laws
      have n:=constant_regular F N gp nonlinear cap (part.trans sub) phys dp gap tame (fun z hz=>laws z (part hz)) reg
      simp only [Nat.mul_zero,Nat.zero_add] at split
      exact (split.trans n).trans ((Nat.le_mul_of_pos_left _ (show 0<2*K1_14_4.seedDegree H*4 by positivity)).trans (Nat.le_add_left ..))
  · have fit:179662≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
    exact NativeSurfaceCount.round_price (NativeSurfaceCount.price_equation F sub hn N gp nonlinear (Nat.pos_of_ne_zero zero)
      cap ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) char phys dp gap fit tame laws roots)

end
end Research6969.WordRates
end Z6969Source0847

-- Source: Research6969.OrdinaryGeometry
section Z6969Source0848
set_option autoImplicit true
namespace Research6969.OrdinaryGeometry
open _root_.Research6969
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation atX jetAt)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField Surface ProjectedProduct)
open _root_.Lower6960 B2351.Lower6960
open Far6969RescueGeometry (Model Family OnSurface)
open _root_.Research6966 B2351.Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open JointLedger (Book)
open Finset Polynomial
open scoped Classical Differential
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat} {Crt:CRTLift D}
variable {m:Book} {gc:ℕ} (P:Prefix6969Early.Packet F Crt m.fee m.ordinateCredit m.seedCredit gc m.seedMass)
abbrev remaining:=Γ\P.paid

theorem remaining_marks : ∀z∈remaining P,∃q∈P.parents,OnSurface F q z :=
  fun z hz=>(P.cover z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2

variable {G:Pade.Row SeedField} (N:Native G) {H J:Equation}
variable (S:OffFirst.Parts F (remaining P) P.parents N.poly P.projected H J)

theorem owners:NativeAffineRows.Owned F S.onLabels (NearBook.owning N.poly P.parents) N:=by
  intro z hz
  obtain ⟨q,hq,atQ⟩:=S.onSurface z hz
  exact ⟨q,hq,(mem_filter.mp hq).2,atQ⟩

theorem laws (gp:G.primitive):∀z∈S.onLabels,WordRates.law F N z :=
  fun z hz=>by obtain ⟨_,_,hit,atQ⟩:=owners P N S z hz;exact NativeGraphMarks.mark_law N gp hit atQ

theorem invoice (hi:M.overhead.toNat≤2733) (degreeCap:3≤gc) (moff:JointProjection.Product (NearBook.outside N.poly P.parents) J)
    {off minG maxOn maxSeed:ℕ} (offDeg:J.natDegree≤off) (tiny:off<64) (safe:(2*off-1)*m.seedMass<p)
    (lower:minG≤P.projected.natDegree) (gd:S.onEq.natDegree≤maxOn) (seed:K1_14_4.seedDegree S.onEq≤maxSeed)
    (mode:Bool) (fixed y z:ℤ)
    (onCost:(S.onLabels.card:ℤ)≤(gc:ℤ)^2+fixed+y*S.onEq.natDegree+z*K1_14_4.seedDegree S.onEq):
    (Γ.card:ℤ)≤OrdinaryLedger.due m gc off minG maxOn maxSeed mode fixed y z := by
  let v:=K1_14_4.seedDegree J
  have cap:v≤m.seedMass:=((Nat.le_add_right ..).trans_eq S.seed).trans P.seed_cap
  have pay:=JointMarked.owned_count F (S.offSub.trans sdiff_subset) hi J moff.primitive moff.separable
    (offDeg.trans_lt tiny) le_rfl ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 offDeg) _) cap).trans_lt safe)
    S.offRoots
  have tail:=pay.trans (GraphLedger.marked_fee offDeg ((Nat.le_add_right ..).trans (S.degree.le.trans P.degree_cap)) degreeCap)
  have total:Γ.card≤P.paid.card+(S.onLabels.card+S.offLabels.card):=by
    rw [S.partition,Nat.add_comm]
    exact card_le_card_sdiff_add_card
  have prefixPaid:P.paid.card+m.ordinateCredit*(S.onEq.natDegree+J.natDegree)+
      m.seedCredit*(K1_14_4.seedDegree S.onEq+v)≤m.fee:=by
    rw [Nat.add_comm S.onEq.natDegree,S.degree]
    change _+m.seedCredit*(K1_14_4.seedDegree S.onEq+K1_14_4.seedDegree J)≤m.fee
    rw [Nat.add_comm (K1_14_4.seedDegree S.onEq),S.seed]
    exact P.bill
  have ground:minG≤S.onEq.natDegree+J.natDegree:=by rw [Nat.add_comm,S.degree];exact lower
  have seedCap:K1_14_4.seedDegree S.onEq+v≤m.seedMass:=by
    rw [Nat.add_comm];exact S.seed.le.trans P.seed_cap
  exact OrdinaryLedger.counts m gc off minG maxOn maxSeed mode fixed y z total prefixPaid offDeg ground gd seed seedCap
    onCost (by exact_mod_cast tail)

end
end Research6969.OrdinaryGeometry
end Z6969Source0848

-- Source: Research6969.TotalSeedWitness
section Z6969Source0849
set_option autoImplicit true
namespace Research6969.TotalSeedWitness
open _root_.Research6969
noncomputable section
open Polynomial Finset
open K1_14 (Jet Equation Shape L SeedBound)
open K1_14_4 (seedView seedDegree seedDegree_le_iff seedDegree_pow)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField Surface Parent)
open _root_.Research6966 B2351.Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open scoped BigOperators Classical

theorem cleared_bound (A B:Equation) (Q:Jet) (J U u:ℕ)
    (ay:SeedBound A u) (byDeg:SeedBound B u) (degree:Q.natDegree≤J)
    (caps:∀ j,SeedBound (Q.coeff j) U) :
    seedDegree (TerminalProjection.cleared A B Q J)≤U+J*u := by
  have a: (seedView A).totalDegree≤u:=(seedDegree_le_iff ..).mpr ay
  have b: (seedView B).totalDegree≤u:=(seedDegree_le_iff ..).mpr byDeg
  unfold seedDegree TerminalProjection.cleared
  rw [Polynomial.sum_def,map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  have bound:j≤J:=(le_natDegree_of_mem_supp j hj).trans degree
  have row:(seedView (Q.coeff j)).totalDegree≤U:=(seedDegree_le_iff ..).mpr (caps j)
  rw [map_mul,map_mul,map_pow,map_pow]
  calc _ ≤ ((seedView (Q.coeff j)).totalDegree+(seedView B^j).totalDegree)+
        (seedView A^(J-j)).totalDegree :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _)
    _ ≤ (U+j*u)+(J-j)*u :=
      Nat.add_le_add (Nat.add_le_add row ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ b)))
        ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ a))
    _ = _ := by rw [Nat.add_assoc,←Nat.add_mul,Nat.add_sub_of_le bound]

/-- A triangular test controls the total degree across the two seeds on
the very same native projected product used in all the other tests. -/
theorem triangular {h agreement r top:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive)
    (phys:HelperPhysicalModel.Model Crt N.poly) {parents:Finset Surface} {H:Equation}
    (chosen:NativeWitnessBank.witnessed N parents H) (bank:P1_7.Bank) {envelope:Shape}
    (u:ℕ) (seeded:K1_14_2.UsesSeed N.poly) (char:bank.shape.U<K1.p) (charB:bank.shape.B<K1.p)
    {L0 lower:ℕ} (physical:L0≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (ulo:lower≤K1_14_2_2_2_1.seedDegree N.poly) (uhi:∀ j,SeedBound (N.poly.coeff j) u)
    (wide:bank.shape.B*(131071-h)≤top) (pos:0<top)
    (nodes:P1_7_1.nodeRows bank.shape=bank.nodeRows)
    (pole:P1_7_1.groupedPoleMoment bank.shape.B bank.shape.J≤bank.poleMoment)
    (surplus:P1_7.debit h bank + ∑ W∈range top,HelperAvoidance.debitAt bank.shape h top W
      G.graphDegree 1 L0 (HelperAvoidance.triSlots bank.shape.U lower) <
      K1_14.triangle bank.shape.U*K1_14.shapeSum bank.shape (fun q j=>top+j-q*(131071-h)))
    (cut:top-1+2*h*r<bank.shape.m*agreement) (fits:TerminalBanks.inside bank.shape envelope)
    (small:r+1<K1.p) (geo:∀ q∈parents,Parent q) (pass:∀ q∈parents,TerminalBanks.Pass Crt word agreement envelope q) :
    (r+1)*seedDegree H≤bank.shape.U+bank.shape.J*u := by
  have nd:=NativeGraphMarks.slope_degree N gp
  obtain ⟨Q,mem,avoid⟩:=HelperAvoidance.triangle_avoiding hp hl Crt word bank phys (NativeWitnessBank.irreducible N gp)
    (by omega) seeded char (HelperWeightCap.native_degree N gp).ge nd.ge physical ulo charB pos wide nodes pole surplus
  have qn:Q≠0:=fun eq=>avoid (eq ▸ dvd_zero _)
  have coeff (j i:ℕ) (nz:(Q.coeff j).coeff i≠0):=
    K1_14_1.evaluated_shape Crt word mem j i nz
  have cap:Q.natDegree≤bank.shape.J := by
    have z : (Q.coeff Q.natDegree).coeff Q.leadingCoeff.natDegree≠0 := by
      rw [Polynomial.coeff_natDegree,Polynomial.coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr qn)
    exact (coeff _ _ z).2.1
  have qs (j):SeedBound (Q.coeff j) bank.shape.U:=by
    intro i
    by_cases nz:(Q.coeff j).coeff i=0
    · simp [nz]
    · exact (coeff j i nz).2.2
  let _:=UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Equation)
  let _:=UniqueFactorizationMonoid.toNormalizedGCDMonoid Equation
  have eq:=NativeProjectedWitness.graph_eq N gp
  have nz:=TerminalProjection.integral_nonzero_of_avoids (den N) (rhs N) Q bank.shape.J cap
    (NativeGraphExceptional.den_ne N gp) (eq ▸ N.primitive) (eq ▸ avoid)
  have div:=chosen.2 Q bank.shape.J (r+1) cap (fun q hq=>TerminalBanks.retained_order
    Crt word (geo q hq) (pass q hq) fits small cut mem)
  have le:=MvPolynomial.totalDegree_le_of_dvd_of_isDomain (map_dvd seedView div)
    ((map_ne_zero_iff _ seedView.injective).mpr nz)
  change seedDegree (H^(r+1))≤seedDegree (TerminalProjection.cleared _ _ Q _) at le
  rw [seedDegree_pow chosen.1.primitive.ne_zero] at le
  exact le.trans (cleared_bound (den N) (rhs N) Q _ _ _ (uhi 1)
    (fun i=>by simpa [rhs,coeff_neg] using uhi 0 i) cap qs)

end
end Research6969.TotalSeedWitness
end Z6969Source0849

-- Source: Research6969.TerminalWitness
section Z6969Source0850
set_option autoImplicit true
namespace Research6969.TerminalWitness
open _root_.Research6969
noncomputable section
open _root_.Research6966 B2351.Research6966
open Finset
open K1_14 (L Shape Equation SeedBound)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent SeedField)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree)
open PhysicalWindow (Request Triangular Rectangle Cover agreement)
open PadeNativeQuotient (Native)
open HelperAvoidance (debitAt rectSlots)
open HelperWindowIntervals (box axis)
open HelperWindowNative (orient)
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

structure Fits (b:Request) (first last:ℕ) (env:Shape):Prop where
  rank:P3_7_1.BankOK b.bank
  shape:TerminalBanks.inside b.shape env
  narrow:b.shape.J<131071-last
  slope:b.slope=1
  seedChar:b.shape.U<K1.p
  order:b.reserve+1<K1.p
  push:2*b.reserve≤b.shape.B
  wide:Lower6960.HelperSource.WidthGuard b.bank agreement first b.reserve

private theorem room {b:Request} {first last h:ℕ} {env:Shape} (fit:Fits b first last env)
    (lo:first≤h) (hi:h≤131070) :
    b.shape.B*(131071-h)≤b.top h ∧ 0<b.top h ∧ b.top h-1+2*h*b.reserve<b.shape.m*agreement := by
  have v:=Lower6960.HelperSource.width_at_height b.bank agreement first h b.reserve lo (by omega) fit.push fit.wide
  change b.shape.B*(131071-h)<b.top h at v
  have nt:0<b.top h:=(Nat.zero_le _).trans_lt v
  refine ⟨v.le,nt,?_⟩
  change 0<b.shape.m*agreement-2*h*b.reserve at nt
  change b.shape.m*agreement-2*h*b.reserve-1+2*h*b.reserve<b.shape.m*agreement
  omega

theorem triangular {b:Request} {first last h:ℕ} {env:Shape} (fits:Fits b first last env) {ends:List ℕ}
    (checked:Cover (Triangular b) last first ends) (lo:first≤h) (hi:h≤last) (pos:0<h) (legal:h≤131070)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L) {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive)
    (phys:HelperPhysicalModel.Model Crt N.poly) {S:Finset Surface} {H:Equation} (project:NativeWitnessBank.witnessed N S H)
    (degree:G.graphDegree=b.jet) (seeded:UsesSeed N.poly)
    (physical:b.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (low:b.seed≤seedDegree N.poly) {u:ℕ} (high:∀j,SeedBound (N.poly.coeff j) u)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement env q) :
    (b.reserve+1)*H.natDegree≤b.shape.B+(G.graphDegree-1)*b.shape.J ∧
    (b.reserve+1)*K1_14_4.seedDegree H≤b.shape.U+b.shape.J*u := by
  obtain ⟨l,r,lh,hr,rt,cert⟩:=PhysicalWindow.covered checked lo hi
  have s:=PhysicalWindow.triangle_positive b pos lh hr (fits.narrow.trans_le (Nat.sub_le_sub_left rt _))
    (fits.slope ▸ Nat.zero_lt_one) cert
  rw [←degree,fits.slope] at s
  obtain ⟨wide,nt,cut⟩:=room fits lo legal
  have axisHigh (j i:ℕ) (z:Fin 2):((N.poly.coeff j).coeff i).degreeOf z≤u:=
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans (high j i)
  have d:=NativeWitnessBank.triangular pos legal Crt word N gp phys project b.bank (fun _=>u) seeded
    fits.seedChar fits.rank.moment.2 physical low axisHigh wide nt fits.rank.nodes fits.rank.moment.1
    s cut fits.shape fits.order geo pass
  exact ⟨d.1,TotalSeedWitness.triangular pos legal Crt word N gp phys project b.bank u seeded fits.seedChar
    fits.rank.moment.2 physical low high wide nt fits.rank.nodes fits.rank.moment.1 s cut fits.shape fits.order geo pass⟩

private theorem area_orient (narrow : Fin 2) (U : Fin 2 → ℕ) :
    KoalaRect.area (orient narrow U) = KoalaRect.area U := by
  fin_cases narrow
  · change (U 1+1)*(U 0+1) = (U 0+1)*(U 1+1)
    exact Nat.mul_comm _ _
  · rfl

private theorem sum_orient (narrow : Fin 2) (U : Fin 2 → ℕ) :
    orient narrow U 0+orient narrow U 1 = U 0+U 1 := by
  fin_cases narrow
  · change U 1+U 0=U 0+U 1
    exact Nat.add_comm _ _
  · rfl

private theorem slots_orient (narrow : Fin 2) (U d : Fin 2 → ℕ) :
    rectSlots (orient narrow U) (orient narrow d) = rectSlots U d := by
  funext k
  have fit : (∀ z,k*orient narrow d z ≤ orient narrow U z) ↔ (∀ z,k*d z ≤ U z) := by
    fin_cases narrow
    · constructor <;> intro h z <;> fin_cases z
      · exact h 1
      · exact h 0
      · exact h 1
      · exact h 0
    · constructor <;> intro h z <;> fin_cases z
      · exact h 0
      · exact h 1
      · exact h 0
      · exact h 1
  unfold rectSlots
  by_cases room : ∀ z,k*d z ≤ U z
  · rw [ite_eq_left (fit.mpr room),ite_eq_left room]
    have eq : (fun z => orient narrow U z-k*orient narrow d z) =
        orient narrow (fun z => U z-k*d z) := by
      funext z
      by_cases same : z=narrow <;> simp only [orient,same,ite_true,ite_false]
    rw [eq,area_orient]
  · rw [ite_eq_right (fun h => room (fit.mp h)),ite_eq_right room]


theorem rectangle {b:Request} {first last h v:ℕ} {env:Shape} (fits:Fits b first last env) {ends:List ℕ}
    (checked:Cover (Rectangle b v) last first ends) (vfit:v≤b.shape.U)
    (lo:first≤h) (hi:h≤last) (pos:0<h) (legal:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {S:Finset Surface} {H:Equation} (project:NativeWitnessBank.witnessed N S H)
    (degree:G.graphDegree=b.jet) (seeded:UsesSeed N.poly)
    (physical:b.weight≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (j:Fin 2) (low:b.seed≤PadeNativeQuotient.axis N.poly j) (width:Fin 2→ℕ)
    (high:∀ k i z,((N.poly.coeff k).coeff i).degreeOf z≤width z)
    (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word agreement env q) :
    (b.reserve+1)*H.natDegree≤b.shape.B+(G.graphDegree-1)*b.shape.J ∧
    (b.reserve+1)*KoalaRect.axisDegree H j≤v+b.shape.J*width j := by
  obtain ⟨l,r,lh,hr,rt,cert⟩:=PhysicalWindow.covered checked lo hi
  have s:=PhysicalWindow.rectangle_positive b v pos lh hr (fits.narrow.trans_le (Nat.sub_le_sub_left rt _))
    (fits.slope ▸ Nat.zero_lt_one) cert
  rw [←degree,fits.slope] at s
  obtain ⟨wide,nt,cut⟩:=room fits lo legal
  let U:=orient j (box b.shape.U v)
  let lower:=orient j (axis b.seed)
  have slots:U 0+U 1≤b.shape.U:=by
    dsimp only [U];rw [sum_orient];change b.shape.U-v+v≤b.shape.U;rw [Nat.sub_add_cancel vfit]
  have low' z:lower z≤PadeNativeQuotient.axis N.poly z:=by
    by_cases eq:z=j
    · subst z;simpa [lower,orient,axis] using low
    · simp [lower,orient,axis,eq]
  have cost:KoalaRect.rectDebit h b.bank.nodeRows b.bank.poleMoment U+
      (∑ W∈range (b.top h),debitAt b.shape h (b.top h) W G.graphDegree 1 b.weight (rectSlots U lower)) <
      KoalaRect.area U*K1_14.shapeSum b.shape (fun q k=>b.top h+k-q*(131071-h)):=by
    dsimp only [U,lower]
    rw [KoalaRect.rectDebit,area_orient,sum_orient,slots_orient]
    exact s
  have d:=NativeWitnessBank.rectangle pos legal Crt word N gp phys project U lower width seeded
    fits.seedChar fits.rank.moment.2 physical low' high slots wide nt fits.rank.nodes.le fits.rank.moment.1
    cost cut fits.shape fits.order geo pass
  exact ⟨d.1,by simpa [U,orient,box] using d.2 j⟩

end
end Research6969.TerminalWitness
end Z6969Source0850

end Merged_Z6969Pack0636

-- merged module R6966ProofNearTerminalGeometry
section Merged_R6966ProofNearTerminalGeometry

set_option Elab.async false

namespace Research6966.NearTerminal
open _root_.Research6966
open Finset Polynomial
open K1 (p I)
open K1_14 (Jet Equation L)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (seedDegree seedDegree_le)
open K1_14_3 (Surface Parent ProjectedProduct SeedField SeedClosure)
open PadeNativeQuotient (Native axis axis_le)

open NearBook

open scoped Polynomial Classical
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

theorem axis_seed (P : Jet) (z : Fin 2) : axis P z≤seedDegree P :=
  (axis_le ..).mpr (fun j i=>
    (MvPolynomial.degreeOf_le_totalDegree ..).trans ((seedDegree_le P _).mp le_rfl j i))

theorem seeded_of_positive {P : Jet} (pos : 0<seedDegree P) : K1_14_2.UsesSeed P := by
  unfold K1_14_2.UsesSeed
  by_contra! none
  exact (Nat.not_le_of_lt pos) ((seedDegree_le P 0).mpr none)



























































































end
end Research6966.NearTerminal

end Merged_R6966ProofNearTerminalGeometry

end B2351
