import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.TJoin60
import ProximityPrize.SubmissionBinaryLower.TEdgeBonus70
set_option linter.all false
set_option Elab.async false
section ProofsExpenseGoal69
set_option linter.all false
set_option Elab.async false
section UnitExpenseGoal69
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
/-- The cost implication used by both terminal reductions. Its proof is supplied
when the two independent parts of the certificate are combined. -/
class ExpenseProof69 : Prop where
 settle {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤315865000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤319150000+1145*x 6)
  (extra65:StableGuard63 x z)
  (e8gate:eighthGuard64 x z)
  (log:Bill x z):terminalPrices x z
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
end UnitExpenseGoal69
end ProofsExpenseGoal69

section ProofsTEdgeEnd70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430 B6430Wall1R B6430Wall1Hasse2
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] Ndom
theorem edge_range70 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (input:NativeInputs A r) (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (sites:Finset L) :
 let H:ℤ:=((2^j:ℕ):ℤ)
 let ySrc:=alphaY (C A.eta) B.num B.den
 EdgeRange70 H ySrc.natDegree (B6444Jet.Mass (A.secondG B) ySrc sites):=by
 intro H ySrc
 have bn:=input.bn
 have width:=input.width
 have num:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.second_G_degree B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps:=B6444Jet.joint53 A B j J e Jn en gPow dPow num sites
 have levels:H=16 ∨ H=32 ∨ H=64 ∨ H=128 ∨ H=256 ∨ H=512 ∨ 1024≤H:=by
  by_cases up:10≤j
  ·have b:(2:ℕ)^10≤2^j:=Nat.pow_le_pow_right (by decide) up
   unfold H;omega
  unfold H
  clear * - level up
  interval_cases j <;> norm_num
 let y:ℤ:=ySrc.natDegree
 let m:=B6444Jet.Mass (A.secondG B) ySrc sites
 have rows:(H=16) ∨
   (H=32 ∧ y≤18560 ∧ 3*m≤17408+1*y) ∨
   (H=32 ∧ 18624≤y) ∨
   (H=64 ∧ y≤2560) ∨
   (H=64 ∧ 2560≤y ∧ y≤9344 ∧ 20*m≤0+11*y) ∨
   (H=64 ∧ 9472≤y ∧ y≤11904 ∧ 25*m≤0+13*y) ∨
   (H=64 ∧ 12032≤y ∧ y≤14208 ∧ 255*m≤13056+128*y) ∨
   (H=64 ∧ 14336≤y) ∨
   (H=128 ∧ 256≤y ∧ y≤8192 ∧ 5*m≤400+2*y) ∨
   (H=128 ∧ 8448≤y) ∨
   (H=256 ∧ 512≤y ∧ y≤3584 ∧ 3*m≤0+1*y) ∨
   (H=256 ∧ 4096≤y) ∨
   (H=512 ∧ 1024≤y ∧ y≤3072 ∧ 8*m≤y-1016) ∨
   (H=512 ∧ 4096≤y) ∨
   (H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y) ∨
   (1024≤H ∧ 4096≤y):=by
  rcases levels with h|h|h|h|h|h|h
  ·exact Or.inl h
  ·have b:= (B6444Jet.caps46 A B j J e Jn en gPow dPow num sites).level32_50 h
   have c:=caps.p32 h
   rw[h]
   clear * - b c y m
   unfold y m ySrc at *
   norm_num <;> omega
  ·have b:=B6444Jet.mass64_69 A B j J e Jn en gPow dPow num sites h
   rw[h]
   clear * - b y m
   unfold y m ySrc at *
   norm_num <;> omega
  ·have b:=B6444Jet.mass128_69 A B j J e Jn en gPow dPow num sites h
   rw[h]
   clear * - b y m
   unfold y m ySrc at *
   norm_num <;> omega
  ·have b:=caps.p256 h
   rw[h]
   clear * - b y m
   unfold y m ySrc at *
   norm_num <;> omega
  ·have b:=caps.p512 h
   rw[h]
   clear * - b y m
   unfold y m ySrc at *
   norm_num <;> omega
  have highY:2*H≤y:=by
   have hj:=A.locator_height_le_6422 B bn width j J e gPow dPow
   obtain ⟨low,high,ld,_,split⟩:=native_locator_exact_split j hj
   have deg:=A.locator_degree_exact_6422 B j J e gPow dPow low high ld split
   have val:y=max (2*H+4*(B.den.natDegree:ℤ)) (4*H*((J+high*e).natDegree:ℤ)):=by
    unfold y ySrc H
    rw[deg,pow_add]
    push_cast
    ring_nf
   omega
  have last:(H=1024 ∧ 2048≤y ∧ y≤2048 ∧ 1*m≤1+0*y) ∨ (1024≤H ∧ 4096≤y):=by
   by_cases equal:H=1024
   ·have b:=caps.p1024 equal
    unfold y m ySrc at *
    omega
   have high:=caps.pow (show 1024<H by omega)
   omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (last))))))))))))))
 exact rows
private theorem edge_degree70 {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
   (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[terminal_sum_degree _ S hv,spatialDegree_extend _ _ nz,spatialDegree_algebraMap]

theorem edge_bypass70 (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (root:EL)
 (hf:rho data=root^(2^(j-2))) (hdr:rationalDerivative root≠0)
 (hRz:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0) :
 Bypass69 A B r:=by
 intro cut pole T₀ tn cn pn moved
 right
 right
 let l:=j-2
 let h:ℤ:=2^l
 let H:ℤ:=((2^j:ℕ):ℤ)
 let ySrc:=alphaY (C A.eta) B.num B.den
 let y:ℤ:=ySrc.natDegree
 let log:=rationalDerivative root/root
 let sites:=(((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
       terminalSupport (ext (planeMap pole))) ∪ terminalSupport (ext (planeMap B.den))) ∪
       terminalSupport log
 let m:=B6444Jet.Mass (A.secondG B) ySrc sites
 have lj:l+2=j:=by dsimp only[l];omega
 have hl:2≤l:=by omega
 have hh:H=4*h:=by dsimp only[H,h];rw[←lj,Nat.cast_pow,Nat.cast_ofNat,pow_add];ring
 have rn:root≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:h*(∑ x∈sites,ord x log)≤ -h:=by
  rw[terminal_sum_degree _ sites Finset.subset_union_right]
  have ld:spatialDegree log≤ -1:=terminal_log_degree rn hdr
  have :=mul_le_mul_of_nonneg_left ld (show 0≤h by dsimp only[h];positivity)
  rwa[mul_neg_one] at this
 have ac:=account data input j J e Jn en gPow dPow df sites (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans
     (Finset.subset_union_left.trans Finset.subset_union_left)))
 have cs:=edge_degree70 cn sites (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
 have ps:=edge_degree70 pn sites (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_left))
 obtain ⟨bonus,bcap,bp⟩:=edge_bonus70 data input j l level lj J e Jn en df gPow dPow root hdr hRz
       sites (Finset.subset_union_right.trans Finset.subset_union_left)
 have ye:(y:ℚ)=yDegree (terminalCoordinates A B r):=by
  dsimp only[y,ySrc];rw[Int.cast_natCast,source_coordinate (A:=A) (B:=B) (r:=r)]
 have ht:2*H≤y:=by
  have ly:=long_height69 (B:=B) input j J e gPow dPow (r:=r)
  rw[←ye] at ly
  dsimp only[H];exact_mod_cast ly
 have bc:8*((∑ x∈sites,bonus x:ℤ):ℚ)≤
     6*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
  have pp:=Int.cast_le (R:=ℚ).mpr bcap
  push_cast at pp
  rw[denominator_coordinate (A:=A) (B:=B) (r:=r),
     source_coordinate (A:=A) (B:=B) (r:=r)] at pp
  push_cast
  linarith only[pp]
 have ledger:EdgeLedger70 (terminalCoordinates A B r) h H y m cut.natDegree pole.natDegree (rebate49 D cut pole):=by
  refine ⟨?_,?_,ye,hh,ht,B6444Jet.jointDirect53 _ _ _⟩
  ·intro q proof
   refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ac,dn,bc,?_⟩
   have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
     edge_at70 data input cut pole T₀ (moved data) j l q proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
   simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
     ← Finset.mul_sum,cs,ps] at pp
   exact pp
  intro q price proof
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,(∑x∈sites,(refund49 D cut pole x:ℤ)),_,ac,dn,bc,?_,?_⟩
  ·exact_mod_cast refund49_sum D cut pole sites
  have pp:=Finset.sum_le_sum (s:=sites) (fun x _ =>
    edge_at72 data input cut pole T₀ (moved data) j l q price proof hl lj J e Jn en gPow dPow root hdr hf x (bp x))
  simp only[EdgeRate70.due,EdgeRate70.value,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,cs,ps] at pp
  exact pp
 exact edgePaid70 ledger (edge_range70 B input j level J e Jn en gPow dPow sites)
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeEnd70
