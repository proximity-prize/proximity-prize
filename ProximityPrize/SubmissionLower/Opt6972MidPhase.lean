import ArkLib.ToMathlib.MvPolynomial.SupportWeight
import ProximityPrize.SubmissionLower.HighCore82258PrefixProcess
import ProximityPrize.SubmissionLower.HighCore82258Source
import ProximityPrize.SubmissionLower.MiscMomFast
import ProximityPrize.SubmissionLower.R6966ProofPadeNativeQuotient
import ProximityPrize.SubmissionLower.R6966ProofPadeResidualBank
import ProximityPrize.SubmissionLower.R6966ProofWordSurfaceInterpolation

set_option Elab.async true
-- merged module: R6960RescueSourceReceipt2
section
section ZMerged_R6966ProofHelperBankRank
set_option Elab.async true

namespace Research6966.HelperBankRank
open Polynomial Finset Module
open K1_14 (FX L Seeds Jet Equation Shape)
open K1_14_1 (PoleData CRTLift centerEval evaluated_shape evaluated_mono)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open KoalaRect (rectEvaluated rectComplete area)
open scoped Polynomial
noncomputable section
set_option maxSynthPendingDepth 18
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private theorem read_positions (P:Finset (ℕ×ℕ)) (V:Submodule FX Jet)
    (slots:Submodule FX Seeds) [FiniteDimensional FX slots]
    (fits:∀ Q∈V,∀ j i,(Q.coeff j).coeff i∈slots)
    (lead:∀ Q∈V,Q≠0 → (Q.natDegree,Q.leadingCoeff.natDegree)∈P) :
    finrank FX V≤P.card*finrank FX slots := by
  let coord (t:P):↥V→ₗ[FX]Seeds:=(((lcoeff Seeds t.val.2).restrictScalars FX).comp
    ((lcoeff Equation t.val.1).restrictScalars FX)).comp V.subtype
  let read:↥V→ₗ[FX](P→slots):=LinearMap.pi (fun t=>(coord t).codRestrict _ (fun Q=>fits Q.val Q.property ..))
  have inj:Function.Injective read:=by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro q h
    apply Subtype.ext
    by_contra ne
    have nz:q.val≠0:=ne
    let t:P:=⟨(q.val.natDegree,q.val.leadingCoeff.natDegree),lead q.val q.property nz⟩
    have test:=congrArg (fun v:P→slots=>(v t).val) (LinearMap.mem_ker.mp h)
    change (q.val.coeff q.val.natDegree).coeff q.val.leadingCoeff.natDegree=0 at test
    rw [coeff_natDegree,coeff_natDegree] at test
    exact (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)) test
  have out:=LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype,sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at out
  exact out

def cells (s:Shape) (h W t a b wt:ℕ) : Finset (ℕ×ℕ) :=
  if t*a≤s.B ∧ t*b≤s.J ∧ t*wt≤W then
    PadeFiltered.physicalWindow (s.B-t*a) (s.J-t*b) (131071-h) (W-t*wt) else ∅

private theorem power_jet {N:Jet} (nz:N≠0) (t:ℕ) : jetDegree (N^t)=t*jetDegree N := by
  induction t with
  | zero=>simp [jetDegree]
  | succ t ih=>rw [pow_succ,jetDegree_mul (pow_ne_zero _ nz) nz,ih,Nat.succ_mul]

private theorem power_seed {N:Jet} (nz:N≠0) (t:ℕ) : seedDegree (N^t)=t*seedDegree N := by
  induction t with
  | zero=>simp [seedDegree]
  | succ t ih=>rw [pow_succ,seedDegree_mul (pow_ne_zero _ nz) nz,ih,Nat.succ_mul]

/-- Both seed geometries use the same physical position set. This theorem
also applies when the common divisor is a product of distinct primes. -/
theorem bank_rank {h W t:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (s:Shape) (U:Fin 2→ℕ) {N:Jet} (M:HelperPhysicalModel.Model Crt N) (nn:N≠0)
    (force:∀ P∈rectComplete Crt word s W U,N^t∣centerEval P) :
    let wt:=RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw
    let count:=(cells s h W t (jetDegree N) N.natDegree wt).card
    finrank FX (rectEvaluated Crt word s W U)≤count*
      (if ∀ z,t*PadeNativeQuotient.axis N z≤U z then area (fun z=>U z-t*PadeNativeQuotient.axis N z) else 0) ∧
    finrank FX (rectEvaluated Crt word s W U)≤count*
      (if t*seedDegree N≤s.U then K1_14.triangle (s.U-t*seedDegree N) else 0) := by
  classical
  dsimp only
  let step:=131071-h
  let wt:=RawPhysicalDegree.weight step (step-1) M.raw
  let V:=PadeResidualBank.residual Crt word s W U N t
  let pts:=cells s h W t (jetDegree N) N.natDegree wt
  have restored:=PadeResidualBank.restore Crt word s W U N t force
  let Lmul:=Algebra.lmul FX Jet (N^t)
  have inj:Function.Injective Lmul:=fun _ _ eq=>mul_left_cancel₀ (pow_ne_zero t nn) eq
  have same:finrank FX (rectEvaluated Crt word s W U)=finrank FX V := by
    rw [←restored]
    exact (Submodule.equivMapOfInjective Lmul inj V).finrank_eq.symm
  have src {q:Jet} (mem:q∈V):N^t*q∈rectEvaluated Crt word s W U:=restored ▸ (show
    Lmul q∈V.map Lmul from ⟨q,mem,rfl⟩)
  have totals {Q:Jet} (mem:Q∈V) (nz:Q≠0):t*seedDegree N+seedDegree Q≤s.U := by
    have source:=KoalaRect.rectEvaluated_le Crt word s W U (src mem)
    have deg:seedDegree (N^t*Q)≤s.U:= (seedDegree_le ..).mpr (by
      intro j i
      by_cases z:((N^t*Q).coeff j).coeff i=0
      · simp [z]
      · exact (evaluated_shape Crt word source j i z).2.2)
    rwa [seedDegree_mul (pow_ne_zero _ nn) nz,power_seed nn] at deg
  have axes {Q:Jet} (mem:Q∈V) (nz:Q≠0) (z:Fin 2):
      t*PadeNativeQuotient.axis N z+PadeNativeQuotient.axis Q z≤U z := by
    have cap: PadeNativeQuotient.axis (N^t*Q) z≤U z:=(PadeNativeQuotient.axis_le ..).mpr
      (fun j i=>KoalaRect.rectEvaluated_axis Crt word (src mem) j i z)
    rwa [PadeNativeQuotient.axis_mul (pow_ne_zero _ nn) nz,PadeNativeQuotient.axis_pow nn] at cap
  have leading (Q:Jet) (mem:Q∈V) (nz:Q≠0):(Q.natDegree,Q.leadingCoeff.natDegree)∈pts := by
    let j:=Q.natDegree
    let i:=Q.leadingCoeff.natDegree
    have a:=KoalaRect.rectEvaluated_le Crt word s W U (src mem)
    have jc:jetDegree (N^t*Q)≤s.B:=(jetDegree_le ..).mpr (fun j i ne=>(evaluated_shape Crt word a j i ne).1)
    have sn:=mul_ne_zero (pow_ne_zero t nn) nz
    have top:((N^t*Q).coeff (N^t*Q).natDegree).coeff (N^t*Q).leadingCoeff.natDegree≠0 := by
      rw [coeff_natDegree,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr sn)
    have lim: (N^t*Q).natDegree≤s.J := (evaluated_shape Crt word a _ _ top).2.1
    rw [jetDegree_mul (pow_ne_zero _ nn) nz,power_jet nn] at jc
    rw [natDegree_mul (pow_ne_zero _ nn) nz,natDegree_pow] at lim
    have total:i+j≤jetDegree Q:=(jetDegree_le ..).mp le_rfl j i (by
      dsimp only [i,j];rw [coeff_natDegree,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz))
    have nonzero:K1_14_1_4.rawPosition Crt j i Q≠0 := by
      have top:=K1_14_1_4.specialized_leading Crt nz
      change (((K1_14_1_4.specialized Crt Q).coeff j).coeff i)≠0
      rw [show j=(K1_14_1_4.specialized Crt Q).natDegree from top.1.symm,coeff_natDegree,
        show i=(K1_14_1_4.specialized Crt Q).leadingCoeff.natDegree from top.2.1.symm,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr top.2.2)
    have paid:step*i+(step-1)*j+t*wt≤W := by
      by_contra no
      have bound:V≤(K1_14_1_4.rawPosition Crt j i).ker := by
        apply Submodule.span_le.mpr
        rintro S ⟨P,inSource,id⟩
        by_contra ne
        exact no (M.physical_support hp hl word inSource.1 id j i ne)
      exact nonzero (bound mem)
    change (j,i)∈cells s h W t (jetDegree N) N.natDegree wt
    rw [cells,ite_eq_left (by omega)]
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · change (j,i)∈PadeRank.positions (s.B-t*jetDegree N+1) (s.J-t*N.natDegree+1)
      change t*N.natDegree+j≤s.J at lim
      simp [PadeRank.positions];omega
    · exact Nat.le_sub_of_add_le paid
  rw [same]
  constructor
  · split
    · let U':=fun z=>U z-t*PadeNativeQuotient.axis N z
      have bound:=read_positions pts V (WordSurfaceInterpolation.rect (Fin 2) FX U') (by
        intro Q mem j i
        apply WordSurfaceInterpolation.in_rect.mpr
        intro z
        by_cases zero:Q=0
        · simp [zero]
        · exact (PadeNativeQuotient.axis_le ..).mp (by
            have p:=axes mem zero z
            change PadeNativeQuotient.axis Q z≤U z-t*PadeNativeQuotient.axis N z;omega) j i) leading
      rw [WordSurfaceInterpolation.rectangle_dimension,Fin.prod_univ_two] at bound
      exact bound
    · rename_i no
      have bot:V=⊥:=le_antisymm (by
        intro Q mem;by_contra n;exact no (fun z=>(Nat.le_add_right _ _).trans (axes mem n z))) bot_le
      rw [bot,finrank_bot,mul_zero]
  · split
    · have bound:=read_positions pts V (MvPolynomial.restrictTotalDegree (Fin 2) FX (s.U-t*seedDegree N)) (by
        intro Q mem j i
        apply (MvPolynomial.mem_restrictTotalDegree ..).mpr
        by_cases zero:Q=0
        · simp [zero]
        · have s:=totals mem zero
          exact (seedDegree_le ..).mp (by omega : seedDegree Q≤_ ) j i) leading
      rw [K1_14_2_1_2.seed_finrank] at bound
      exact bound
    · rename_i no
      have bot:V=⊥:=le_antisymm (by
        intro Q mem;by_contra n;exact no ((Nat.le_add_right _ _).trans (totals mem n))) bot_le
      rw [bot,finrank_bot,mul_zero]

end
end Research6966.HelperBankRank

end ZMerged_R6966ProofHelperBankRank

section ZMerged_R6960RescueSourceReceipt2
set_option Elab.async true

-- merged module R6966ProofHelperWindowPrefix
section Merged_R6966ProofHelperWindowPrefix

set_option Elab.async true

-- merged module R6966ProofRectangularHelperShift
section Merged_R6966ProofRectangularHelperShift

namespace Research6966.RectangularHelperShift
open Polynomial Finset Module
open K1_14 (FX L Jet Shape seedHasse)
open K1_14_1 (SeedPoly PoleData CRTLift centerEval)
open K1_14_1_3 (seedCoeff translation sourceHasse mapCoeffs_coeff cleared sourceX evaluatedHasse evaluatedHasse_eq centerEval_clear)
open KoalaRect (rectComplete rectEvaluated rectShaped)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem seed_axis (i z:Fin 2) (r:ℕ) (P:SeedPoly) : (seedCoeff i r P).degreeOf z≤P.degreeOf z := by
  classical
  let w:Fin 2→ℕ:=Pi.single z 1
  let w':Option (Fin 2)→ℕ:=fun j=>j.elim 0 w
  let g (j:Fin 2):MvPolynomial (Option (Fin 2)) L:=
    MvPolynomial.X (some j)+if j=i then MvPolynomial.X none else 0
  have scalar (Q:SeedPoly) : Q∈MvPolynomial.restrictWeightAtMost w (Q.degreeOf z) := by
    apply MvPolynomial.mem_restrictWeightAtMost.mpr
    intro e he;rw [show e.weight w=e z from Finsupp.weight_single_one_apply _ _]
    exact MvPolynomial.le_degreeOf_of_mem_support z he
  have subst:=MvPolynomial.bind₁_mem_restrictWeightAtMost (w:=w) (v:=w') (f:=g) (by
    intro j
    apply Submodule.add_mem
    · exact MvPolynomial.X_mem_restrictWeightAtMost w' _ le_rfl
    · by_cases yes:j=i
      · rw [ite_eq_left yes];exact MvPolynomial.X_mem_restrictWeightAtMost w' _ (Nat.zero_le _)
      · rw [ite_eq_right yes];exact Submodule.zero_mem _) (scalar P)
  have eq:translation (R:=L) i=(MvPolynomial.optionEquivLeft L (Fin 2)).toAlgHom.comp (MvPolynomial.bind₁ g) := by
    apply MvPolynomial.algHom_ext
    intro j;by_cases yes:j=i <;> simp [translation,g,yes]
  change ((translation i P).coeff r).degreeOf z≤_
  rw [eq]
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro e he
  have h:=MvPolynomial.mem_restrictWeightAtMost.mp subst (e.optionElim r)
    ((MvPolynomial.mem_support_coeff_optionEquivLeft L).mp he)
  change (e.optionElim r).weight (fun j=>j.elim 0 w)≤_ at h
  simpa [Finsupp.weight_optionElim,w,Finsupp.weight_single_one_apply] using h

theorem cleared_rect {h:ℕ} (D:PoleData h) (i:Fin 2) (r:ℕ) {Q:K1_14_1.Source}
    {U:Fin 2→ℕ} (fits:rectShaped U Q) : rectShaped U (cleared D i r Q) := by
  classical
  intro j k a e nz z
  by_contra above
  apply nz
  change K1_14_1.coeffAt (cleared D i r Q) j k a e=0
  simp only [cleared,K1_14_1.coeffAt,K1_14_1.jetConstant,RingHom.comp_apply]
  rw [coeff_C_mul,coeff_C_mul,coeff_mul,MvPolynomial.coeff_sum]
  simp only [sourceX,coeff_map,MvPolynomial.coeff_C_mul,sourceHasse,mapCoeffs_coeff]
  apply sum_eq_zero
  rintro ⟨b,c⟩ _
  let A:=((Q.coeff j).coeff k).coeff c
  change _*(seedCoeff i r A).coeff e=0
  by_contra live
  have cap:A.degreeOf z≤U z:=MvPolynomial.degreeOf_le_iff.mpr
    (fun d hd=>fits j k c d (MvPolynomial.mem_support_iff.mp hd) z)
  have on:=MvPolynomial.le_degreeOf_of_mem_support z (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul live))
  exact above (on.trans ((seed_axis i z r A).trans cap))

theorem shifted {h} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L) {s:Shape} {W:ℕ} {U:Fin 2→ℕ} {P:Jet}
    (mem:P∈rectEvaluated Crt word s W U) (i:Fin 2) (r:ℕ) :
    seedHasse i r P∈rectEvaluated Crt word s (W+2*h*r) U := by
  let target:=rectEvaluated Crt word s (W+2*h*r) U
  have sub:rectEvaluated Crt word s W U ≤ target.comap (evaluatedHasse i r) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Q,q,rfl⟩
    have m:cleared D i r Q∈rectComplete Crt word s (W+2*h*r) U :=
      ⟨⟨⟨K1_14_1_3.ambient_cleared D q.1.1.1 i r,K1_14_1_3_1.proof h D word s Q q.1.1.2 i r⟩,
        K1_14_1_3_2.proof h D Crt s Q q.1.2 i r⟩,cleared_rect D i r q.2⟩
    have he:centerEval (cleared D i r Q)∈target:=Submodule.subset_span ⟨_,m,rfl⟩
    rw [centerEval_clear] at he
    have nc:algebraMap L[X] FX ((D.block i)^(2*r))≠0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective L[X] FX)).mpr (pow_ne_zero _ (D.monic i).ne_zero)
    exact (target.smul_mem_iff nc).mp he
  rw [←evaluatedHasse_eq]
  exact sub mem

theorem mono {h} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (U:Fin 2→ℕ)
    {W V:ℕ} (le:W≤V) :rectEvaluated Crt word s W U ≤rectEvaluated Crt word s V U :=
  Submodule.span_mono (Set.image_mono (show rectComplete Crt word s W U≤rectComplete Crt word s V U from
    inf_le_inf_right _ (K1_14_1.complete_mono Crt word rfl rfl rfl le_rfl le)))

theorem all_axes {h} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (W:ℕ) :
    rectEvaluated Crt word s W (fun _=>s.U)=K1_14_1.evaluated Crt word s W := by
  apply le_antisymm (KoalaRect.rectEvaluated_le ..)
  apply Submodule.span_le.mpr
  rintro _ ⟨P,hP,rfl⟩
  apply Submodule.subset_span
  refine ⟨P,⟨hP,?_⟩,rfl⟩
  intro j i a e nz z
  have eligible:K1_14_1.trueEligible h s W j i a e:=by by_contra no;exact nz (hP.1.1 j i a e no)
  have sz:=eligible.2.2.1
  rw [K1_14_1_5.seedWeight_eq] at sz
  change e z≤s.U
  fin_cases z
  · exact (Nat.le_add_right (e 0) (e 1)).trans sz
  · exact (Nat.le_add_left (e 1) (e 0)).trans sz

/-- Absence of an avoiding row at one rectangular cutoff forces the
same seed-dependent prime to the full layer power at every earlier cutoff. -/
theorem common_power {h W top:ℕ} (hp:0<h) (lt:W<top) {D:PoleData h} (Crt:CRTLift D)
    (word:K1.I→L) (s:Shape) (U:Fin 2→ℕ) {G:Jet} (irr:Irreducible G) (slope:0<G.natDegree)
    (uses:K1_14_2.UsesSeed G) (small:s.U<K1.p)
    (common:∀ Q∈rectEvaluated Crt word s (top-1) U,G∣Q) :
    ∀ P∈rectComplete Crt word s W U,G^(1+(top-1-W)/(2*h))∣centerEval P := by
  intro P mem
  have row:centerEval P∈rectEvaluated Crt word s W U:=Submodule.subset_span ⟨P,mem,rfl⟩
  by_cases zero:centerEval P=0
  · rw [zero];exact dvd_zero _
  apply Lower6960.PowerLayers.forced_power hp lt irr slope uses zero
    (common _ (mono Crt word s U (by omega) row)) small
  · intro j i
    by_cases z:((centerEval P).coeff j).coeff i=0
    · simp [z]
    · exact (K1_14_1.evaluated_shape Crt word (KoalaRect.rectEvaluated_le Crt word s W U row) j i z).2.2
  · intro i r cap
    exact common _ (mono Crt word s U cap (shifted Crt word row i r))

end
end Research6966.RectangularHelperShift

end Merged_R6966ProofRectangularHelperShift

-- merged module R6966ProofHelperAvoidance
section Merged_R6966ProofHelperAvoidance

namespace Research6966.HelperAvoidance
open Polynomial Finset Module
open K1_14 (Shape FX L Jet shapeSum triangle)
open K1_14_1 (CRTLift PoleData centerEval)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open KoalaRect (area rectEvaluated rectComplete rectDebit)
open HelperBankRank (cells)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def power (N h W:ℕ):=1+(N-1-W)/(2*h)

def rectSlots (U widths:Fin 2→ℕ) (k:ℕ):ℕ :=
  if ∀z,k*widths z≤U z then area (fun z=>U z-k*widths z) else 0

def triSlots (U width k:ℕ):ℕ := if k*width≤U then triangle (U-k*width) else 0

def debitAt (s:Shape) (h N W a b L:ℕ) (slots:ℕ→ℕ):ℕ :=
  let t:=power N h W
  (cells s h W t a b L).card*slots t

private theorem cells_mono (s:Shape) (h W k:ℕ) {a A b B L L':ℕ} (aa:a≤A) (bb:b≤B) (ll:L≤L') :
    cells s h W k A B L' ⊆cells s h W k a b L := by
  intro t ht
  have ax:=Nat.mul_le_mul_left k aa
  have bx:=Nat.mul_le_mul_left k bb
  have lx:=Nat.mul_le_mul_left k ll
  unfold cells at ht ⊢
  split at ht
  · rename_i room
    rw [ite_eq_left (by omega)]
    obtain ⟨pos,weight⟩:=mem_filter.mp ht
    apply mem_filter.mpr
    constructor
    · simp [PadeRank.positions] at pos ⊢;omega
    · exact weight.trans (Nat.sub_le_sub_left lx W)
  · simp at ht

private theorem rect_mono (U:Fin 2→ℕ) {a b:Fin 2→ℕ} (axis:∀ z,a z≤b z) (k:ℕ) :
    rectSlots U b k≤rectSlots U a k := by
  unfold rectSlots
  split
  · rename_i room
    rw [ite_eq_left (fun z=>(Nat.mul_le_mul_left k (axis z)).trans (room z))]
    exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.sub_le_sub_left (Nat.mul_le_mul_left k (axis 0)) _))
      (Nat.succ_le_succ (Nat.sub_le_sub_left (Nat.mul_le_mul_left k (axis 1)) _))
  · exact Nat.zero_le _

private theorem tri_mono (U:ℕ) {a b:ℕ} (le:a≤b) (k:ℕ) : triSlots U b k≤triSlots U a k := by
  have less:=Nat.mul_le_mul_left k le
  unfold triSlots
  split
  · rename_i room
    rw [ite_eq_left (less.trans room)]
    unfold triangle
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)
  · exact Nat.zero_le _

private theorem width {h N:ℕ} {s:Shape} (nz:0<N) (wide:s.B*(131071-h)≤N) :
    K1_14_1.rawWidthCond h s (N-1) := by
  intro q hq j _
  rw [Nat.sub_add_cancel nz]
  exact (Nat.mul_le_mul_right _ hq).trans (wide.trans (Nat.le_add_right N j))

theorem rect_contradiction {h N:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (U widths:Fin 2→ℕ) {F:Jet}
    (M:HelperPhysicalModel.Model Crt F) (fn:F≠0) {a b L0 nodes moment:ℕ}
    (aCap:a≤jetDegree F) (bCap:b≤F.natDegree) (lCap:L0≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw)
    (axes:∀ z,widths z≤PadeNativeQuotient.axis F z) (box:U 0+U 1≤s.U) (small:s.B<K1.p)
    (nz:0<N) (wide:s.B*(131071-h)≤N) (num:P1_7_1.nodeRows s≤nodes)
    (pole:P1_7_1.groupedPoleMoment s.B s.J≤moment)
    (positive:rectDebit h nodes moment U + ∑ W∈range N,debitAt s h N W a b L0 (rectSlots U widths) <
      area U*shapeSum s (fun q j=>N+j-q*(131071-h)))
    (force:∀ W<N,∀ P∈rectComplete Crt word s W U,F^(power N h W)∣centerEval P) : False := by
  have floor:=KoalaRect.rectRankFloor hp hl (hl.trans_lt (by decide)) Crt word s (N-1) U box small
    (width nz wide) num pole
  rw [Nat.sub_add_cancel nz] at floor
  have cost (W:ℕ) (hw:W∈range N) : finrank FX (rectEvaluated Crt word s W U)≤debitAt s h N W a b L0 (rectSlots U widths) := by
    have rank:=(HelperBankRank.bank_rank hp hl Crt word s U M fn (force W (mem_range.mp hw))).1
    exact rank.trans (Nat.mul_le_mul (card_le_card (cells_mono s h W _ aCap bCap lCap)) (rect_mono U axes _))
  exact (Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left (sum_le_sum cost) _))) positive

/-- A positive physical rectangle supplies an avoiding row in that exact
rectangle, with no assumptions on its seed derivatives. -/
theorem rect_avoiding {h N:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (U widths:Fin 2→ℕ) {F:Jet}
    (M:HelperPhysicalModel.Model Crt F) (prime:Irreducible F) (slope:0<F.natDegree)
    (seeded:K1_14_2.UsesSeed F) (char:s.U<K1.p) {a b L0 nodes moment:ℕ}
    (aCap:a≤jetDegree F) (bCap:b≤F.natDegree) (lCap:L0≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw)
    (axes:∀ z,widths z≤PadeNativeQuotient.axis F z) (box:U 0+U 1≤s.U) (small:s.B<K1.p)
    (nz:0<N) (wide:s.B*(131071-h)≤N) (num:P1_7_1.nodeRows s≤nodes)
    (pole:P1_7_1.groupedPoleMoment s.B s.J≤moment)
    (positive:rectDebit h nodes moment U + ∑ W∈range N,debitAt s h N W a b L0 (rectSlots U widths) <
      area U*shapeSum s (fun q j=>N+j-q*(131071-h))) :
    ∃ Q∈rectEvaluated Crt word s (N-1) U,¬F∣Q := by
  classical
  by_contra! common
  exact rect_contradiction hp hl Crt word s U widths M prime.ne_zero aCap bCap lCap axes box small
    nz wide num pole positive (fun W hw=>RectangularHelperShift.common_power hp hw Crt word s U prime slope seeded char common)

theorem triangle_contradiction {h N:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) (bank:P1_7.Bank) {F:Jet}
    (M:HelperPhysicalModel.Model Crt F) (fn:F≠0) {a b L0 u:ℕ}
    (aCap:a≤jetDegree F) (bCap:b≤F.natDegree) (lCap:L0≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw)
    (uCap:u≤seedDegree F) (small:bank.shape.B<K1.p)
    (nz:0<N) (wide:bank.shape.B*(131071-h)≤N) (num:P1_7_1.nodeRows bank.shape=bank.nodeRows)
    (pole:P1_7_1.groupedPoleMoment bank.shape.B bank.shape.J≤bank.poleMoment)
    (positive:P1_7.debit h bank + ∑ W∈range N,debitAt bank.shape h N W a b L0 (triSlots bank.shape.U u) <
      triangle bank.shape.U*shapeSum bank.shape (fun q j=>N+j-q*(131071-h)))
    (force:∀ W<N,∀ P∈rectComplete Crt word bank.shape W (fun _=>bank.shape.U),F^(power N h W)∣centerEval P) : False := by
  have floor:=Lower6960.HelperSource.crt_rank_floor Crt word bank hp hl num pole small (N-1) (width nz wide)
  unfold K1_14_1.rawVolumeAt at floor
  rw [Nat.sub_add_cancel nz] at floor
  have cost (W:ℕ) (hw:W∈range N) : finrank FX (K1_14_1.evaluated Crt word bank.shape W) ≤
      debitAt bank.shape h N W a b L0 (triSlots bank.shape.U u) := by
    rw [←RectangularHelperShift.all_axes]
    have rank:=(HelperBankRank.bank_rank hp hl Crt word bank.shape (fun _=>bank.shape.U) M fn (force W (mem_range.mp hw))).2
    exact rank.trans (Nat.mul_le_mul (card_le_card (cells_mono bank.shape h W _ aCap bCap lCap)) (tri_mono _ uCap _))
  exact Nat.not_lt_of_ge (floor.trans (Nat.add_le_add_left (sum_le_sum cost) _)) positive

theorem triangle_avoiding {h N:ℕ} (hp:0<h) (hl:h≤131070) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) (bank:P1_7.Bank) {F:Jet}
    (M:HelperPhysicalModel.Model Crt F) (prime:Irreducible F) (slope:0<F.natDegree)
    (seeded:K1_14_2.UsesSeed F) (char:bank.shape.U<K1.p) {a b L0 u:ℕ}
    (aCap:a≤jetDegree F) (bCap:b≤F.natDegree) (lCap:L0≤RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw)
    (uCap:u≤seedDegree F) (small:bank.shape.B<K1.p)
    (nz:0<N) (wide:bank.shape.B*(131071-h)≤N) (num:P1_7_1.nodeRows bank.shape=bank.nodeRows)
    (pole:P1_7_1.groupedPoleMoment bank.shape.B bank.shape.J≤bank.poleMoment)
    (positive:P1_7.debit h bank + ∑ W∈range N,debitAt bank.shape h N W a b L0 (triSlots bank.shape.U u) <
      triangle bank.shape.U*shapeSum bank.shape (fun q j=>N+j-q*(131071-h))) :
    ∃ Q∈K1_14_1.evaluated Crt word bank.shape (N-1),¬F∣Q := by
  classical
  by_contra! common
  rw [←RectangularHelperShift.all_axes] at common
  exact triangle_contradiction hp hl Crt word bank M prime.ne_zero aCap bCap lCap uCap small nz wide num pole
    positive (fun W hw=>RectangularHelperShift.common_power hp hw Crt word bank.shape _
      prime slope seeded char common)

end
end Research6966.HelperAvoidance

end Merged_R6966ProofHelperAvoidance

-- merged module R6966ProofHelperWindowPrefix
section Merged_R6966ProofHelperWindowPrefix

namespace Research6966.HelperWindowPrefix
open Finset
open K1_14 (Shape shapeSum)
open PadeFiltered (physicalWindow)
set_option maxHeartbeats 1100000

private theorem grade_sum (stop B J w : ℕ) (hw : 0 < w) :
    (∑ W ∈ range stop, (physicalWindow B J w W).card) =
      ∑ q ∈ range (B+1), ∑ j ∈ range (min q J+1), (stop+j-w*q) := by
  let s : Shape := ⟨0,B,J,0⟩
  have point (t : ℕ × ℕ) :
      (∑ W ∈ range stop, if w*t.2+(w-1)*t.1 ≤ W then 1 else 0) =
        stop+t.1-w*(t.1+t.2) := by
    have hj : t.1 ≤ w*(t.1+t.2) := by
      have h := Nat.mul_le_mul_right (t.1+t.2) (show 1 ≤ w from hw)
      omega
    have eq := K1_14_4.sum_interval stop t.1 (w*(t.1+t.2)) 0 1 hj
    rw [Nat.sub_zero, Nat.one_mul] at eq
    rw [← eq]
    apply sum_congr rfl
    intro W hW
    simp only [Nat.add_zero, mem_range.mp hW, and_true]
    have rel : w*(t.1+t.2) = w*t.2+(w-1)*t.1+t.1 := by
      rw [Nat.mul_add]
      have exp := congrArg (fun v => v*t.1) (Nat.sub_add_cancel hw : w-1+1=w)
      rw [Nat.add_mul, Nat.one_mul] at exp
      omega
    simp only [rel, Nat.add_le_add_iff_right]
  calc
    _ = ∑ W ∈ range stop, ∑ t ∈ PadeRank.positions (B+1) (J+1),
          if w*t.2+(w-1)*t.1 ≤ W then 1 else 0 := by
      apply sum_congr rfl
      intro W _
      rw [physicalWindow, card_filter]
    _ = ∑ t ∈ PadeRank.positions (B+1) (J+1), (stop+t.1-w*(t.1+t.2)) := by
      rw [sum_comm]; exact sum_congr rfl (fun t _ => point t)
    _ = ∑ j ∈ range (J+1), ∑ q ∈ Ico j (B+1), (stop+j-w*q) := by
      rw [PadeRank.positions, sum_filter, sum_product]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      have range_eq : (range (B+1)).filter (fun i => j+i < B+1) = range (B+1-j) := by
        ext i; simp only [mem_filter, mem_range]; omega
      rw [range_eq, sum_Ico_eq_sum_range]
    _ = _ := K1_14_4.shapeSum_swap s (fun q j => stop+j-w*q)

private def trianglePart (stop n w : ℕ) : ℕ :=
  let moment := n*(n+1)*(n+2)
  (3*stop*(n+1)*(n+2)+moment-2*w*moment)/6

private def tailPart (stop n r J w : ℕ) : ℕ :=
  let length := r-n
  (length*(2*stop*(J+1)+J*(J+1))-w*(J+1)*(r+n+1)*length)/2

/-- Cumulative physical-window volume below an exclusive weight cutoff.
The complete triangle, the complete strip, and one partial grade are
evaluated with natural arithmetic. The equality requires `J < w`. -/
def volume (stop B J w : ℕ) : ℕ :=
  if stop = 0 then 0 else
    let last := min B ((stop-1)/w)
    let n := min last J
    let length := min (last+1) J - (w*(last+1)-stop)
    trianglePart stop n w + tailPart stop n last J w +
      if last < B then length*(length+1)/2 else 0

private theorem row_scaled (stop q J w : ℕ) (live : w*q ≤ stop) :
    2*(∑ j ∈ range (J+1), (stop+j-w*q))+2*w*q*(J+1) =
      2*stop*(J+1)+J*(J+1) := by
  have move (j : ℕ) : stop+j-w*q = (stop-w*q)+j := by omega
  simp_rw [move]
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have hs := sum_range_id_mul_two (J+1)
  rw [Nat.add_sub_cancel] at hs
  have ht := Nat.sub_add_cancel live
  nlinarith only [hs, congrArg (fun x => 2*(J+1)*x) ht]

private theorem triangle_scaled (stop n w : ℕ) (live : w*n ≤ stop) :
    6*(∑ q ∈ range (n+1), ∑ j ∈ range (q+1), (stop+j-w*q))+2*w*n*(n+1)*(n+2) =
      3*stop*(n+1)*(n+2)+n*(n+1)*(n+2) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ]
    have prev := ih ((Nat.mul_le_mul_left w (Nat.le_succ n)).trans live)
    have row := row_scaled stop (n+1) (n+1) w live
    nlinarith only [prev, congrArg (3*·) row]

private theorem triangle_eq (stop n w : ℕ) (live : w*n ≤ stop) :
    (∑ q ∈ range (n+1), ∑ j ∈ range (q+1), (stop+j-w*q)) = trianglePart stop n w := by
  have eq := triangle_scaled stop n w live
  unfold trianglePart
  dsimp only
  rw [show 2*w*(n*(n+1)*(n+2)) = 2*w*n*(n+1)*(n+2) by ring, ← eq,
    Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]

private theorem tail_scaled (stop n count J w : ℕ) (live : w*(n+count) ≤ stop) :
    2*(∑ i ∈ range count, ∑ j ∈ range (J+1), (stop+j-w*(n+1+i)))+
      w*(J+1)*(2*n+count+1)*count = count*(2*stop*(J+1)+J*(J+1)) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [sum_range_succ]
    have prev := ih ((Nat.mul_le_mul_left w (Nat.add_le_add_left (Nat.le_succ count) n)).trans live)
    have flip : n+(count+1)=n+1+count := by omega
    have row := row_scaled stop (n+1+count) J w (flip ▸ live)
    nlinarith only [prev,row]

private theorem tail_eq (stop n r J w : ℕ) (nr : n ≤ r) (live : w*r ≤ stop) :
    (∑ q ∈ Ico (n+1) (r+1), ∑ j ∈ range (J+1), (stop+j-w*q)) =
      tailPart stop n r J w := by
  rw [sum_Ico_eq_sum_range, show r+1-(n+1)=r-n by omega]
  have live' : w*(n+(r-n)) ≤ stop := by rwa [Nat.add_sub_of_le nr]
  have eq := tail_scaled stop n (r-n) J w live'
  have h := (show 2*n+(r-n)+1=r+n+1 by omega)
  rw [h] at eq
  unfold tailPart
  dsimp only
  rw [← eq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem partial_scaled (J gap : ℕ) :
    2*(∑ j ∈ range (J+1), (j-gap)) = (J-gap)*(J-gap+1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    by_cases h : gap ≤ J
    · rw [show J+1-gap = J-gap+1 by omega]
      ring
    · rw [show J-gap=0 by omega, show J+1-gap=0 by omega]

private theorem partial_eq (stop q J w : ℕ) (dead : stop ≤ w*q) :
    (∑ j ∈ range (J+1), (stop+j-w*q)) =
      (J-(w*q-stop))*(J-(w*q-stop)+1)/2 := by
  have move (j : ℕ) : stop+j-w*q = j-(w*q-stop) := by omega
  simp_rw [move]
  rw [← partial_scaled, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- The closed form computes the same cumulative dimension as summing
every physical weight. A positive slope exponent can add only one
partial grade when the slope cap is below the physical step. -/
theorem volume_eq_sum (stop B J w : ℕ) (narrow : J < w) :
    volume stop B J w = ∑ W ∈ range stop, (physicalWindow B J w W).card := by
  classical
  have hw : 0 < w := by omega
  rw [grade_sum stop B J w hw]
  by_cases z : stop = 0
  · subst stop
    rw [volume, ite_eq_left rfl]
    symm
    apply sum_eq_zero
    intro q _
    apply sum_eq_zero
    intro j hj
    have jle : j ≤ q := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_left _ _)
    have qle := Nat.mul_le_mul_right q (show 1 ≤ w from hw)
    omega
  rw [volume, ite_eq_right z]
  dsimp only
  let last := min B ((stop-1)/w)
  let n := min last J
  let grade (q : ℕ) := ∑ j ∈ range (min q J+1), (stop+j-w*q)
  have lB : last ≤ B := min_le_left _ _
  have nl : n ≤ last := min_le_left _ _
  have nJ : n ≤ J := min_le_right _ _
  have live : w*last ≤ stop := by
    have h := (Nat.le_div_iff_mul_le hw).mp (show last ≤ (stop-1)/w from min_le_right _ _)
    rw [Nat.mul_comm last w] at h
    omega
  have complete : (∑ q ∈ range (last+1), grade q) =
      trianglePart stop n w+tailPart stop n last J w := by
    rw [← sum_range_add_sum_Ico grade (Nat.succ_le_succ nl)]
    congr 1
    · rw [← triangle_eq stop n w ((Nat.mul_le_mul_left w nl).trans live)]
      apply sum_congr rfl
      intro q hq
      unfold grade
      rw [min_eq_left ((Nat.lt_succ_iff.mp (mem_range.mp hq)).trans nJ)]
    · rw [← tail_eq stop n last J w nl live]
      apply sum_congr rfl
      intro q hq
      have jle : J ≤ q := by
        have lo := (mem_Ico.mp hq).1
        have hi := (mem_Ico.mp hq).2
        dsimp only [n] at lo
        omega
      unfold grade
      rw [min_eq_right jle]
  change trianglePart stop n w+tailPart stop n last J w+
    (if last < B then
      (min (last+1) J-(w*(last+1)-stop))*(min (last+1) J-(w*(last+1)-stop)+1)/2
    else 0) = ∑ q ∈ range (B+1), grade q
  rw [← sum_range_add_sum_Ico grade (Nat.succ_le_succ lB), complete]
  congr 1
  by_cases more : last < B
  · rw [ite_eq_left more]
    have exactLast : last = (stop-1)/w := by
      dsimp only [last] at more ⊢
      omega
    have dead : stop ≤ w*(last+1) := by
      have h := (Nat.div_lt_iff_lt_mul hw).mp (show (stop-1)/w < last+1 by omega)
      rw [Nat.mul_comm (last+1) w] at h
      omega
    rw [sum_eq_single (last+1)]
    · exact (partial_eq _ _ _ _ dead).symm
    · intro q hq ne
      have lo := (mem_Ico.mp hq).1
      have paid := Nat.mul_le_mul_left w (show last+2 ≤ q by omega)
      rw [show last+2=(last+1)+1 by omega, Nat.mul_add, Nat.mul_one] at paid
      apply sum_eq_zero
      intro j hj
      have jle := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_right q J)
      omega
    · intro notMem
      exact (notMem (mem_Ico.mpr ⟨le_rfl, Nat.succ_lt_succ more⟩)).elim
  · rw [ite_eq_right more, show last=B by omega, Ico_self, sum_empty]

/-- The same closed form is the leading term in the helper rank floor. -/
theorem volume_eq_shapeSum (s : Shape) (stop w : ℕ) (narrow : s.J < w) :
    volume stop s.B s.J w = shapeSum s (fun q j => stop+j-w*q) := by
  exact (volume_eq_sum stop s.B s.J w narrow).trans (grade_sum stop s.B s.J w (by omega))

end Research6966.HelperWindowPrefix

end Merged_R6966ProofHelperWindowPrefix

end Merged_R6966ProofHelperWindowPrefix

-- merged module R6966ProofHelperWindowCertificate
section Merged_R6966ProofHelperWindowCertificate

set_option Elab.async true

-- merged module R6966ProofHelperWindowGrouping
section Merged_R6966ProofHelperWindowGrouping

namespace Research6966.HelperWindowGrouping
open Finset
open K1_14 (Shape)
open HelperAvoidance (power debitAt rectSlots triSlots)
open HelperBankRank (cells)
open HelperWindowPrefix (volume)
open PadeFiltered (physicalWindow)
set_option maxHeartbeats 850000

def sumCount (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumCount f n + f n

theorem sumCount_eq (f : ℕ → ℕ) (n : ℕ) :
    sumCount f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [sumCount]
  | succ n ih => rw [sumCount, ih, sum_range_succ]

/-- One physical layer for the divisor power `k+1`. The start and stop are
exclusive prefixes in the residual window after paying the divisor. -/
def layer (s : Shape) (h N k a b wt : ℕ) : ℕ :=
  if (k+1)*a ≤ s.B ∧ (k+1)*b ≤ s.J then
    let hi := N-2*h*k-(k+1)*wt
    let lo := hi-2*h
    let B := s.B-(k+1)*a
    let J := s.J-(k+1)*b
    volume hi B J (131071-h) - volume lo B J (131071-h)
  else 0

def grouped (s : Shape) (h N a b wt limit : ℕ) (slots : ℕ → ℕ) : ℕ :=
  sumCount (fun k => layer s h N k a b wt * slots (k+1)) limit

private theorem power_eq_window {N h W k : ℕ} (hp : 0 < h) (mem : W < N) :
    power N h W = k+1 ↔ N-2*h*(k+1) ≤ W ∧ W < N-2*h*k := by
  have hs : 0 < 2*h := by omega
  have lo := K1_14_4.power_threshold N (2*h) W 0 k mem hs
  have hi := K1_14_4.power_threshold N (2*h) W 0 (k+1) mem hs
  simp only [Nat.zero_add, Nat.sub_zero] at lo hi
  change k < power N h W ↔ W+2*h*k < N at lo
  change k+1 < power N h W ↔ W+2*h*(k+1) < N at hi
  omega

private theorem shifted_prefix (f : ℕ → ℕ) (stop paid : ℕ) :
    (∑ W ∈ range stop, if paid ≤ W then f (W-paid) else 0) =
      ∑ W ∈ range (stop-paid), f W := by
  classical
  by_cases live : paid ≤ stop
  · rw [← sum_range_add_sum_Ico (fun W => if paid ≤ W then f (W-paid) else 0) live]
    have early : (∑ W ∈ range paid, if paid ≤ W then f (W-paid) else 0) = 0 := by
      apply sum_eq_zero
      intro W hw
      rw [ite_eq_right (Nat.not_le.mpr (mem_range.mp hw))]
    rw [early, Nat.zero_add]
    rw [sum_Ico_eq_sum_range]
    apply sum_congr rfl
    intro W _
    simp only [Nat.le_add_right paid W, ite_true, Nat.add_sub_cancel_left]
  · rw [Nat.sub_eq_zero_of_le (by omega), range_zero, sum_empty]
    apply sum_eq_zero
    intro W hw
    have := mem_range.mp hw
    rw [ite_eq_right (by omega)]

private theorem shifted_interval (f : ℕ → ℕ) (lo hi paid : ℕ) (range_ok : lo ≤ hi) :
    (∑ W ∈ Ico lo hi, if paid ≤ W then f (W-paid) else 0) =
      (∑ W ∈ range (hi-paid), f W)-(∑ W ∈ range (lo-paid), f W) := by
  have eq := sum_range_add_sum_Ico (fun W => if paid ≤ W then f (W-paid) else 0) range_ok
  rw [shifted_prefix, shifted_prefix] at eq
  omega

theorem layer_eq (s : Shape) (h N k a b wt : ℕ) (hp : 0 < h) (narrow : s.J < 131071-h) :
    layer s h N k a b wt =
      ∑ W ∈ range N, if power N h W = k+1 then (cells s h W (k+1) a b wt).card else 0 := by
  classical
  unfold layer
  by_cases room : (k+1)*a ≤ s.B ∧ (k+1)*b ≤ s.J
  · rw [ite_eq_left room]
    dsimp only
    let endW := N-2*h*k
    let startW := N-2*h*(k+1)
    let paid := (k+1)*wt
    let B := s.B-(k+1)*a
    let J := s.J-(k+1)*b
    let f (W : ℕ) := (physicalWindow B J (131071-h) W).card
    have filter_eq : (range N).filter (fun W => power N h W = k+1) = Ico startW endW := by
      ext W
      simp only [mem_filter, mem_range, mem_Ico]
      constructor
      · rintro ⟨mem,eq⟩
        exact (power_eq_window hp mem).mp eq
      · intro interval
        have mem : W < N := interval.2.trans_le (Nat.sub_le _ _)
        exact ⟨mem,(power_eq_window hp mem).mpr interval⟩
    have order : startW ≤ endW := by
      dsimp only [startW,endW]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have lo : endW-paid-2*h = startW-paid := by
      dsimp only [startW,endW,paid]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    change volume (endW-paid) B J (131071-h)-volume (endW-paid-2*h) B J (131071-h) = _
    have nJ : J < 131071-h := (Nat.sub_le _ _).trans_lt narrow
    rw [lo, HelperWindowPrefix.volume_eq_sum _ _ _ _ nJ, HelperWindowPrefix.volume_eq_sum _ _ _ _ nJ,
      ← sum_filter, filter_eq, ← shifted_interval f startW endW paid order]
    apply sum_congr rfl
    intro W _
    by_cases full : paid ≤ W
    · rw [ite_eq_left full, cells, ite_eq_left ⟨room.1,room.2,full⟩]
    · rw [ite_eq_right full, cells, ite_eq_right (fun all => full all.2.2), card_empty]
  · rw [ite_eq_right room]
    symm
    apply sum_eq_zero
    intro W _
    have no : ¬ ((k+1)*a ≤ s.B ∧ (k+1)*b ≤ s.J ∧ (k+1)*wt ≤ W) :=
      fun all => room ⟨all.1,all.2.1⟩
    rw [cells, ite_eq_right no, card_empty]
    split <;> rfl

/-- Group the raw-weight debit into disjoint divisor powers. The caller may
cut off any powers that have zero slot count or cannot fit the degree box. -/
theorem grouped_eq_debit_of_cutoff (s : Shape) (h N a b wt limit : ℕ) (slots : ℕ → ℕ)
    (hp : 0 < h) (narrow : s.J < 131071-h)
    (tail : ∀ k > limit, slots k = 0 ∨ s.B < k*a ∨ s.J < k*b ∨ N ≤ 2*h*(k-1)+k*wt) :
    grouped s h N a b wt limit slots = ∑ W ∈ range N, debitAt s h N W a b wt slots := by
  classical
  rw [grouped, sumCount_eq]
  calc
    _ = ∑ k ∈ range limit, ∑ W ∈ range N,
        if power N h W = k+1 then (cells s h W (k+1) a b wt).card*slots (k+1) else 0 := by
      apply sum_congr rfl
      intro k _
      rw [layer_eq s h N k a b wt hp narrow, sum_mul]
      apply sum_congr rfl
      intro W _
      split <;> simp_all
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro W hW
      let t := power N h W
      have pos : 0 < t := (show 0 < 1 by decide).trans_le (Nat.le_add_right _ _)
      change (∑ k ∈ range limit, if t = k+1 then (cells s h W (k+1) a b wt).card*slots (k+1) else 0) =
        (cells s h W t a b wt).card*slots t
      by_cases active : t ≤ limit
      · have live : t-1 ∈ range limit := mem_range.mpr (by omega)
        rw [sum_eq_single_of_mem (t-1) live]
        · rw [Nat.sub_add_cancel pos, ite_eq_left rfl]
        · intro k _ ne
          rw [ite_eq_right (by omega)]
      · have zero : (cells s h W t a b wt).card*slots t = 0 := by
          rcases tail t (by omega) with fee | aLarge | bLarge | closed
          · rw [fee, Nat.mul_zero]
          · rw [cells, ite_eq_right (fun live => (Nat.not_le.mpr aLarge) live.1), card_empty, Nat.zero_mul]
          · rw [cells, ite_eq_right (fun live => (Nat.not_le.mpr bLarge) live.2.1), card_empty, Nat.zero_mul]
          · have inWindow := (@power_eq_window N h W (t-1) hp (mem_range.mp hW)).mp
                (show power N h W = t-1+1 from (Nat.sub_add_cancel pos).symm)
            have stale : ¬ t*wt ≤ W := by omega
            rw [cells, ite_eq_right (fun live => stale live.2.2), card_empty, Nat.zero_mul]
        rw [zero]
        apply sum_eq_zero
        intro k hk
        have kin := mem_range.mp hk
        rw [ite_eq_right (by omega)]

theorem grouped_eq_debit (s : Shape) (h N a b wt limit : ℕ) (slots : ℕ → ℕ)
    (hp : 0 < h) (narrow : s.J < 131071-h)
    (tail : ∀ k > limit, slots k = 0 ∨ s.B < k*a ∨ s.J < k*b) :
    grouped s h N a b wt limit slots = ∑ W ∈ range N, debitAt s h N W a b wt slots := by
  apply grouped_eq_debit_of_cutoff s h N a b wt limit slots hp narrow
  intro k large
  rcases tail k large with fee | width | slope
  · exact Or.inl fee
  · exact Or.inr (Or.inl width)
  · exact Or.inr (Or.inr (Or.inl slope))


end Research6966.HelperWindowGrouping

end Merged_R6966ProofHelperWindowGrouping

-- merged module R6966ProofHelperWindowIntervals
section Merged_R6966ProofHelperWindowIntervals

namespace Research6966.HelperWindowIntervals
open Finset
open K1_14 (Shape shapeSum triangle)
open HelperAvoidance (debitAt rectSlots triSlots)
open HelperWindowGrouping (sumCount sumCount_eq grouped layer)
open HelperWindowPrefix (volume volume_eq_shapeSum)
set_option maxHeartbeats 850000

private theorem shape_mono (s : Shape) (f g : ℕ → ℕ → ℕ)
    (cap : ∀ q ≤ s.B, ∀ j ≤ min q s.J, f q j ≤ g q j) : shapeSum s f ≤ shapeSum s g := by
  unfold shapeSum
  exact sum_le_sum (fun q hq => sum_le_sum (fun j hj =>
    cap q (Nat.lt_succ_iff.mp (mem_range.mp hq)) j (Nat.lt_succ_iff.mp (mem_range.mp hj))))

theorem volume_mono (s : Shape) {lo hi wLo wHi : ℕ}
    (stop : lo ≤ hi) (step : wLo ≤ wHi) (narrow : s.J < wLo) :
    volume lo s.B s.J wHi ≤ volume hi s.B s.J wLo := by
  rw [volume_eq_shapeSum s _ _ (narrow.trans_le step), volume_eq_shapeSum s _ _ narrow]
  exact shape_mono s _ _ (fun q _ j _ =>
    (Nat.sub_le_sub_right (Nat.add_le_add_right stop j) _).trans
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right q step) _))

private theorem slice_eq (s : Shape) (stop w span : ℕ) (narrow : s.J < w) :
    volume stop s.B s.J w-volume (stop-span) s.B s.J w =
      shapeSum s (fun q j => min span (stop+j-w*q)) := by
  have pieces : volume stop s.B s.J w =
      shapeSum s (fun q j => min span (stop+j-w*q))+volume (stop-span) s.B s.J w := by
    rw [volume_eq_shapeSum s _ _ narrow, volume_eq_shapeSum s _ _ narrow]
    unfold shapeSum
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro j hj
    have jle := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_left q s.J)
    have qw := Nat.mul_le_mul_right q (show 1 ≤ w by omega)
    omega
  omega

theorem slice_mono (B J : ℕ) {lo hi wLo wHi spanLo spanHi : ℕ}
    (stop : lo ≤ hi) (step : wLo ≤ wHi) (span : spanLo ≤ spanHi) (narrow : J < wLo) :
    volume lo B J wHi-volume (lo-spanLo) B J wHi ≤
      volume hi B J wLo-volume (hi-spanHi) B J wLo := by
  let s : Shape := ⟨0,B,J,0⟩
  change volume lo s.B s.J wHi-volume (lo-spanLo) s.B s.J wHi ≤
    volume hi s.B s.J wLo-volume (hi-spanHi) s.B s.J wLo
  rw [slice_eq s _ _ _ (narrow.trans_le step), slice_eq s _ _ _ narrow]
  exact shape_mono s _ _ (fun q _ j _ => min_le_min span
    ((Nat.sub_le_sub_right (Nat.add_le_add_right stop j) _).trans
      (Nat.sub_le_sub_left (Nat.mul_le_mul_right q step) _)))

def cutoff (s : Shape) (agreement h reserve : ℕ) : ℕ := s.m*agreement-2*h*reserve

def layerBound (s : Shape) (agreement reserve lo hi k a b wt : ℕ) : ℕ :=
  if (k+1)*a ≤ s.B ∧ (k+1)*b ≤ s.J then
    let stop := cutoff s agreement lo reserve-2*lo*k-(k+1)*wt
    let B := s.B-(k+1)*a
    let J := s.J-(k+1)*b
    volume stop B J (131071-hi)-volume (stop-2*hi) B J (131071-hi)
  else 0

def bound (s : Shape) (agreement reserve lo hi a b wt limit : ℕ) (slots : ℕ → ℕ) : ℕ :=
  sumCount (fun k => layerBound s agreement reserve lo hi k a b wt * slots (k+1)) limit

theorem debit_le (s : Shape) (agreement reserve lo hi h a b wt limit : ℕ) (slots : ℕ → ℕ)
    (hp : 0 < h) (hl : lo ≤ h) (hh : h ≤ hi) (narrow : s.J < 131071-hi)
    (tail : ∀ k > limit, slots k = 0 ∨ s.B < k*a ∨ s.J < k*b) :
    (∑ W ∈ range (cutoff s agreement h reserve), debitAt s h (cutoff s agreement h reserve) W a b wt slots) ≤
      bound s agreement reserve lo hi a b wt limit slots := by
  have narrow' : s.J < 131071-h := narrow.trans_le (Nat.sub_le_sub_left hh _)
  rw [← HelperWindowGrouping.grouped_eq_debit s h _ a b wt limit slots hp narrow' tail]
  unfold grouped bound
  rw [sumCount_eq, sumCount_eq]
  apply sum_le_sum
  intro k hk
  apply Nat.mul_le_mul_right
  unfold layer layerBound
  split
  · dsimp only
    have cut : cutoff s agreement h reserve ≤ cutoff s agreement lo reserve :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_right reserve (Nat.mul_le_mul_left 2 hl)) _
    have stop : cutoff s agreement h reserve-2*h*k-(k+1)*wt ≤
        cutoff s agreement lo reserve-2*lo*k-(k+1)*wt :=
      Nat.sub_le_sub_right ((Nat.sub_le_sub_right cut _).trans
        (Nat.sub_le_sub_left (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hl)) _)) _
    exact slice_mono _ _ stop (Nat.sub_le_sub_left hh _) (Nat.mul_le_mul_left 2 hh)
      ((Nat.sub_le _ _).trans_lt narrow)
  · exact le_rfl

/-- A bank inequality certified at the two ends of an interval applies at
each integer height in it. The residual debit is bounded as a single
clipped window, preserving the cancellation between its two prefixes. -/
theorem positive (s : Shape) (agreement reserve lo hi h a b wt limit width rate nodes moment : ℕ)
    (slots : ℕ → ℕ) (hp : 0 < h) (hl : lo ≤ h) (hh : h ≤ hi) (narrow : s.J < 131071-hi)
    (tail : ∀ k > limit, slots k = 0 ∨ s.B < k*a ∨ s.J < k*b)
    (cert : width*nodes+hi*rate*moment+bound s agreement reserve lo hi a b wt limit slots <
      width*volume (cutoff s agreement hi reserve) s.B s.J (131071-lo)) :
    width*nodes+h*rate*moment+
        (∑ W ∈ range (cutoff s agreement h reserve), debitAt s h (cutoff s agreement h reserve) W a b wt slots) <
      width*shapeSum s (fun q j => cutoff s agreement h reserve+j-q*(131071-h)) := by
  have pay := debit_le s agreement reserve lo hi h a b wt limit slots hp hl hh narrow tail
  have pole := Nat.mul_le_mul_right moment (Nat.mul_le_mul_right rate hh)
  have cut : cutoff s agreement hi reserve ≤ cutoff s agreement h reserve :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_right reserve (Nat.mul_le_mul_left 2 hh)) _
  have n := narrow.trans_le (Nat.sub_le_sub_left hh 131071)
  have src := volume_mono s cut (Nat.sub_le_sub_left hl _) n
  rw [volume_eq_shapeSum s (cutoff s agreement h reserve) (131071-h) n] at src
  have agree : shapeSum s (fun q j => cutoff s agreement h reserve+j-(131071-h)*q) =
      shapeSum s (fun q j => cutoff s agreement h reserve+j-q*(131071-h)) := by
    simp only [Nat.mul_comm (131071-h)]
  exact ((Nat.add_le_add (Nat.add_le_add_left pole _) pay).trans_lt cert).trans_le
    (Nat.mul_le_mul_left _ (src.trans_eq agree))

def slotLimit (s : Shape) (U u : ℕ) : ℕ := if u = 0 then s.J else min s.J (U/u)

private theorem slot_limit {s : Shape} {U u k : ℕ} (large : slotLimit s U u < k) :
    U < k*u ∨ s.J < k := by
  unfold slotLimit at large
  split at large
  · exact Or.inr large
  · rename_i nz
    by_cases h : s.J < k
    · exact Or.inr h
    · exact Or.inl ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero nz)).mp (by omega))

theorem triangle_tail (s : Shape) (a U u : ℕ) :
    ∀ k > slotLimit s U u, triSlots U u k = 0 ∨ s.B < k*a ∨ s.J < k*1 := by
  intro k large
  rcases slot_limit large with cap | slope
  · exact Or.inl (ite_eq_right (Nat.not_le.mpr cap))
  · exact Or.inr (Or.inr (by simpa only [Nat.mul_one] using slope))

def box (CAP v : ℕ) : Fin 2 → ℕ := ![CAP-v,v]
def axis (u : ℕ) : Fin 2 → ℕ := ![0,u]

theorem rectangle_tail (s : Shape) (a CAP v u : ℕ) :
    ∀ k > slotLimit s v u, rectSlots (box CAP v) (axis u) k = 0 ∨ s.B < k*a ∨ s.J < k*1 := by
  intro k large
  rcases slot_limit large with cap | slope
  · apply Or.inl
    apply ite_eq_right
    intro room
    exact (Nat.not_le.mpr cap) (room 1)
  · exact Or.inr (Or.inr (by simpa only [Nat.mul_one] using slope))

end Research6966.HelperWindowIntervals

end Merged_R6966ProofHelperWindowIntervals

-- merged module R6966ProofHelperWindowCertificate
section Merged_R6966ProofHelperWindowCertificate

set_option Elab.async true

namespace Research6966.HelperWindowCertificate
open Finset
open K1_14 (Shape shapeSum triangle)
open HelperAvoidance (debitAt rectSlots triSlots)
open HelperWindowIntervals (cutoff bound slotLimit triangle_tail rectangle_tail box axis)
open HelperWindowPrefix (volume)
set_option maxHeartbeats 850000

structure Witness where
  degree : ℕ
  rect : Bool
  lower : ℕ
  reserve : ℕ
  m : ℕ
  B : ℕ
  J : ℕ
  v : ℕ
  nodes : ℕ
  pole : ℕ

def agreement : ℕ := 179769
def firstHeight : ℕ := 2330
def lastHeight : ℕ := 2499
def seedCap : ℕ := 510000

def Witness.shape (b : Witness) : Shape :=
  ⟨b.m,b.B,b.J,if b.rect then seedCap else b.v⟩

def Witness.bank (b : Witness) : P1_7.Bank := ⟨b.shape,b.nodes,b.pole⟩

def Witness.weight (b : Witness) : ℕ := b.degree*(131071-lastHeight)-1

def Witness.width (b : Witness) : ℕ :=
  if b.rect then KoalaRect.area (box seedCap b.v) else triangle b.v

def Witness.rate (b : Witness) : ℕ :=
  if b.rect then box seedCap b.v 0+box seedCap b.v 1+2 else 2*(b.v+1)

def Witness.slots (b : Witness) (k : ℕ) : ℕ :=
  if b.rect then rectSlots (box seedCap b.v) (axis b.lower) k else triSlots b.v b.lower k

def Witness.top (b : Witness) (h : ℕ) : ℕ := cutoff b.shape agreement h b.reserve

def Witness.loop (b : Witness) (lo hi : ℕ) : ℕ :=
  bound b.shape agreement b.reserve lo hi b.degree 1 b.weight
    (slotLimit b.shape b.v b.lower) b.slots

def Positive (b : Witness) (lo hi : ℕ) : Prop :=
  b.width*b.nodes+hi*b.rate*b.pole+b.loop lo hi <
    b.width*volume (b.top hi) b.B b.J (131071-lo)

instance (b : Witness) (lo hi : ℕ) : Decidable (Positive b lo hi) := by
  unfold Positive
  infer_instance

def Cover (b : Witness) (lo : ℕ) : List ℕ → Prop
  | [] => lo = lastHeight+1
  | hi :: rest => lo ≤ hi ∧ hi ≤ lastHeight ∧ Positive b lo hi ∧ Cover b (hi+1) rest

theorem cover_height {b : Witness} {endpoints : List ℕ} {lo h : ℕ}
    (cover : Cover b lo endpoints) (low : lo ≤ h) (high : h ≤ lastHeight) :
    ∃ lo hi, lo ≤ h ∧ h ≤ hi ∧ hi ≤ lastHeight ∧ Positive b lo hi := by
  induction endpoints generalizing lo with
  | nil =>
    change lo=lastHeight+1 at cover
    omega
  | cons hi ends ih =>
    obtain ⟨_, hh, pos, tail⟩ := cover
    by_cases first : h ≤ hi
    · exact ⟨lo, hi, low, first, hh, pos⟩
    · exact ih tail (by omega)


theorem weight_room (b : Witness) {h : ℕ} (lo : firstHeight ≤ h) (hi : h ≤ lastHeight)
    (hs : 2*b.reserve ≤ b.B) (hw : b.B*(131071-firstHeight) ≤ b.top firstHeight) :
    b.B*(131071-h) ≤ b.top h := by
  have delta : 131071-firstHeight = (131071-h)+(h-firstHeight) := by
    have last : lastHeight ≤ 131071 := by decide
    omega
  have res : 2*h*b.reserve = 2*firstHeight*b.reserve+(h-firstHeight)*(2*b.reserve) := by
    conv_lhs => rw [show h = firstHeight+(h-firstHeight) by omega]
    ring
  have more := Nat.mul_le_mul_left (h-firstHeight) hs
  have pre : b.B*(131071-firstHeight)+2*firstHeight*b.reserve ≤ b.m*agreement := by
    change b.B*(131071-firstHeight) ≤ b.m*agreement-2*firstHeight*b.reserve at hw
    by_cases nz : b.B*(131071-firstHeight) = 0
    · have bp : 0 < 131071-firstHeight := by decide
      have bz : b.B = 0 := (Nat.mul_eq_zero.mp nz).resolve_right bp.ne'
      have : b.reserve=0 := by omega
      rw [this, Nat.mul_zero, Nat.add_zero, nz]
      exact Nat.zero_le _
    · omega
  change b.B*(131071-h) ≤ b.m*agreement-2*h*b.reserve
  rw [res]
  rw [delta, Nat.mul_add] at pre
  rw [Nat.mul_comm (h-firstHeight) b.B] at more
  omega

theorem cutoff_order (b : Witness) {h : ℕ} (pos : 0 < b.top h) :
    b.top h-1+2*h*b.reserve < b.shape.m*agreement := by
  change 0 < b.m*agreement-2*h*b.reserve at pos
  change b.m*agreement-2*h*b.reserve-1+2*h*b.reserve < b.m*agreement
  omega

structure Verified (b : Witness) : Prop where
  node_eq : P1_7_1.nodeRows b.shape = b.nodes
  pole_ge : P1_7_1.groupedPoleMoment b.B b.J ≤ b.pole
  caps : b.B ≤ 5585 ∧ b.J ≤ 1200 ∧ b.v ≤ seedCap ∧ 0 < b.m ∧ 2*b.reserve ≤ b.B
  width_at_first : b.B*(131071-firstHeight) ≤ b.top firstHeight
  endpoints : ∃ endpoints : List ℕ, Cover b firstHeight endpoints

theorem Verified.raw_positive {b : Witness} (checked : Verified b) {h : ℕ}
    (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) :
    b.width*b.nodes+h*b.rate*b.pole+
        (∑ W ∈ range (b.top h), debitAt b.shape h (b.top h) W b.degree 1 b.weight b.slots) <
      b.width*shapeSum b.shape (fun q j => b.top h+j-q*(131071-h)) := by
  obtain ⟨ends, cover⟩ := checked.endpoints
  obtain ⟨bot, top, hb, ht, htop, cert⟩ := cover_height cover lo hi
  have tail : ∀ k > slotLimit b.shape b.v b.lower,
      b.slots k = 0 ∨ b.shape.B < k*b.degree ∨ b.shape.J < k*1 := by
    intro k big
    cases tag : b.rect
    · simpa only [Witness.slots,tag,Bool.false_eq_true,ite_false] using
        triangle_tail b.shape b.degree b.v b.lower k big
    · simpa only [Witness.slots,tag,ite_true] using
        rectangle_tail b.shape b.degree seedCap b.v b.lower k big
  have pos : 0 < h := (show 0 < firstHeight by decide).trans_le lo
  have narrow : b.shape.J < 131071-top := by
    change b.J < 131071-top
    have small := checked.caps.2.1
    have last : lastHeight = 2499 := rfl
    omega
  exact HelperWindowIntervals.positive b.shape agreement b.reserve bot top h b.degree 1 b.weight _
    b.width b.rate b.nodes b.pole b.slots pos hb ht narrow tail cert

theorem Verified.rectangle {b : Witness} (checked : Verified b) (rect : b.rect = true) {h : ℕ}
    (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) :
    KoalaRect.rectDebit h b.nodes b.pole (box seedCap b.v)+
        (∑ W ∈ range (b.top h),
          debitAt b.shape h (b.top h) W b.degree 1 b.weight (rectSlots (box seedCap b.v) (axis b.lower))) <
      KoalaRect.area (box seedCap b.v)*shapeSum b.shape (fun q j => b.top h+j-q*(131071-h)) := by
  have slots : b.slots = rectSlots (box seedCap b.v) (axis b.lower) := by
    funext k
    simp only [Witness.slots,rect,ite_true]
  simpa only [Witness.width,Witness.rate,slots,rect,ite_true,KoalaRect.rectDebit]
    using checked.raw_positive lo hi

theorem Verified.triangle {b : Witness} (checked : Verified b) (tri : b.rect = false) {h : ℕ}
    (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) :
    P1_7.debit h b.bank+
        (∑ W ∈ range (b.top h), debitAt b.shape h (b.top h) W b.degree 1 b.weight (triSlots b.v b.lower)) <
      triangle b.v*shapeSum b.shape (fun q j => b.top h+j-q*(131071-h)) := by
  have pos := checked.raw_positive lo hi
  have slots : b.slots = triSlots b.v b.lower := by
    funext k
    simp only [Witness.slots,tri,Bool.false_eq_true,ite_false]
  simpa only [Witness.width,Witness.rate,slots,tri,Bool.false_eq_true,ite_false,Nat.mul_left_comm h 2,
    Nat.mul_assoc,P1_7.debit,Witness.bank,Witness.shape] using pos

end Research6966.HelperWindowCertificate

end Merged_R6966ProofHelperWindowCertificate

end Merged_R6966ProofHelperWindowCertificate

-- merged module R6960FreeSource6960
section Merged_R6960FreeSource6960

set_option Elab.async true

-- merged module R6960FreeSource
section Merged_R6960FreeSource
set_option Elab.async true
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Lower6960.FreeSource
open Finset
open K1_14 (Shape FX L shapeSum triangle slots)
open K1_14_1 (PoleData CRTLift evaluated)
open P1_7 (Bank debit)
open P1_7_5 (kept)
open HelperSource (cutoffCount WidthGuard)
def rawGain (s : Shape) (A h r : ℕ) : ℕ :=
  triangle s.U * shapeSum s (fun q j => cutoffCount s A h r+j-q*(131071-h))
theorem gain_eq_raw (s : Shape) (A h r : ℕ) (hk : 1≤131071-h) :
    HelperSource.gain s A h r (s.J+1) 0 0 = rawGain s A h r := by
  unfold HelperSource.gain rawGain shapeSum
  simp only [mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hjs : j<s.J+1 := Nat.lt_succ_of_le (hj'.trans (min_le_right _ _))
  have hjq : j≤q := hj'.trans (min_le_left _ _)
  have hweight : j≤q*(131071-h) := hjq.trans (by
    simpa using Nat.mul_le_mul_left q hk)
  have hwidth : s.m*A+j-q*(131071-h)-2*h*r = cutoffCount s A h r+j-q*(131071-h) := by
    unfold cutoffCount
    omega
  simp [HelperSource.coordinateGain, HelperSource.orderCap, Nat.div_eq_of_lt hjs,
    kept, slots, hwidth]
theorem buffered_fit (t : Bank) (A h r : ℕ) (width : WidthGuard t A h r) :
    (cutoffCount t.shape A h r-1)+2*h*r < t.shape.m*A := by
  change t.shape.B * (131071-h) < t.shape.m*A-2*h*r at width
  unfold cutoffCount
  omega
theorem nonzero_row {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (t : Bank) (A r : ℕ) (hh : 0<h) (hk : h≤131070) (checked : P3_7_1.BankOK t)
    (width : WidthGuard t A h r) (positive : debit h t < rawGain t.shape A h r) :
    ∃ P ∈ evaluated Crt word t.shape (cutoffCount t.shape A h r-1), P≠0 := by
  let N := cutoffCount t.shape A h r
  have hw : t.shape.B*(131071-h)<N := width
  have hs : N-1+1=N := by omega
  have floor := HelperSource.crt_rank_floor Crt word t hh hk checked.nodes checked.moment.1
    checked.moment.2 (N-1) (by
      intro q hq j _
      rw [hs]
      exact (Nat.mul_le_mul_right _ hq).trans (hw.le.trans (Nat.le_add_right N j)))
  unfold K1_14_1.rawVolumeAt at floor
  rw [hs] at floor
  have hf : rawGain t.shape A h r ≤ debit h t +
      ∑ W ∈ range N, Module.finrank FX (evaluated Crt word t.shape W) := floor
  exact HelperSource.nonzero_of_supply Crt word t.shape N (by omega)
def compressedSurplus (t : Bank) (A h r : ℕ) : ℤ :=
  (HelperSource.compressedPhase t.shape A h r (t.shape.J+1) 0 0 0 -
    HelperSource.compressedPhase t.shape A h r (t.shape.J+1) 0 0 1 : ℕ) - (debit h t : ℤ)
theorem compressedSurplus_eq (t : Bank) (A h r : ℕ) :
    compressedSurplus t A h r = HelperSource.surplus t A h r (t.shape.J+1) 0 0 := by
  unfold compressedSurplus HelperSource.surplus
  rw [HelperSource.gain_eq_compressed _ _ _ _ _ _ _ (Nat.succ_pos _)]
theorem rawGain_positive (t : Bank) (A lo h r : ℕ) (hl : lo≤h) (hk : h≤131070)
    (positive : 0<compressedSurplus t A lo r)
    (increasing : compressedSurplus t A lo r ≤ compressedSurplus t A (lo+1) r) :
    debit h t < rawGain t.shape A h r := by
  rw [compressedSurplus_eq t A lo r] at positive
  rw [compressedSurplus_eq t A lo r, compressedSurplus_eq t A (lo+1) r] at increasing
  rw [← gain_eq_raw _ _ _ _ (by omega)]
  exact HelperSource.surplus_positive _ _ _ _ _ _ _ _ hl hk positive increasing
end Lower6960.FreeSource

end Merged_R6960FreeSource

-- merged module R6960FreeSource6960
section Merged_R6960FreeSource6960
set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.FreeSource
open K1_14 (L)
open K1_14_1 (PoleData CRTLift evaluated)
open P1_7 (Bank debit)
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)
open HelperSource (WidthGuard cutoffCount)
private def freeStages : List (ℕ × Bank) :=
  [
   (0,⟨⟨95,132,29,984⟩,27270840320,8956669⟩),
   (1,⟨⟨104,144,32,1074⟩,35837181952,12729182⟩),
   (2,⟨⟨101,140,31,1384⟩,32807845888,11360420⟩),
   (3,⟨⟨124,172,38,1243⟩,60131901440,25559185⟩),
   (4,⟨⟨118,164,36,1593⟩,51745914880,21071762⟩),
   (5,⟨⟨128,177,39,1665⟩,65782415360,28566713⟩),
   (7,⟨⟨158,219,48,1653⟩,122606059520,66089082⟩),
   (10,⟨⟨178,247,54,2036⟩,174543339520,106278128⟩),
   (16,⟨⟨214,297,67,2918⟩,309161623552,226287616⟩),
   (10,⟨⟨178,247,55,2006⟩,176946151424,107778015⟩),
   (20,⟨⟨250,347,78,3255⟩,490108092416,418829988⟩),
   (32,⟨⟨378,524,119,3993⟩,1694923489280,2177690453⟩),
   (31,⟨⟨345,478,108,4305⟩,1284701945856,1504282153⟩),
   (44,⟨⟨470,651,148,5322⟩,3250957582336,5176394869⟩),
   (73,⟨⟨749,1038,236,7729⟩,13115102855168,33302514887⟩),
   (76,⟨⟨722,1000,227,8859⟩,11730838618112,28660654832⟩),
   (103,⟨⟨1011,1401,318,10575⟩,32159926059008,110150758881⟩)
  ]
private def stage (i : Fin 17) : ℕ × Bank := freeStages.get ⟨i.val,i.isLt⟩
def reserve (i : Fin 17) : ℕ := (stage i).1
def bank (i : Fin 17) : Bank := (stage i).2
def cutoff (h : ℕ) (i : Fin 17) : ℕ :=
  cutoffCount (bank i).shape 179818 h (reserve i)-1
structure Checked (i : Fin 17) : Prop where
  debit_ok : P3_7_1.BankOK (bank i)
  reserve_ok : 2*(reserve i)≤(bank i).shape.B
  width_first : WidthGuard (bank i) 179818 2359 (reserve i)
  first : 0<compressedSurplus (bank i) 179818 2359 (reserve i)
  next : compressedSurplus (bank i) 179818 2359 (reserve i) ≤
    compressedSurplus (bank i) 179818 2360 (reserve i)
private theorem checked_from_values (i : Fin 17) (db : P3_7_1.BankOK (bank i))
    (res : 2*(reserve i)≤(bank i).shape.B)
    (width : WidthGuard (bank i) 179818 2359 (reserve i))
    {x y : ℤ} (first : compressedSurplus (bank i) 179818 2359 (reserve i) = x)
    (next : compressedSurplus (bank i) 179818 2360 (reserve i) = y)
    (pos : 0<x) (inc : x≤y) : Checked i := by
  refine ⟨db,res,width,?_,?_⟩
  · rwa [first]
  · rwa [first,next]
private theorem moment_0 : momentEstimate 132 29 = 8956669 := by
  refine moment_from_blocks
    [(128,8556490),(33,400179)] ?_ rfl rfl
  exact ⟨rfl,rfl,True.intro⟩
private theorem checked_0 : Checked 0 := by
  refine checked_from_values 0
    (P3_7_1.checked (bank 0) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_0)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 39105453480) (y := 147368479950) rfl rfl (by decide) (by decide)
private theorem moment_1 : momentEstimate 144 32 = 12729182 := by
  refine moment_from_blocks
    [(128,11505698),(48,1223484)] ?_ rfl rfl
  exact ⟨rfl,rfl,True.intro⟩
private theorem checked_1 : Checked 1 := by
  refine checked_from_values 1
    (P3_7_1.checked (bank 1) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 16080159600) (y := 179886010800) rfl rfl (by decide) (by decide)
private theorem moment_2 : momentEstimate 140 31 = 11360420 := by
  refine moment_from_blocks
    [(128,10480802),(43,879618)] ?_ rfl rfl
  exact ⟨rfl,rfl,True.intro⟩
private theorem checked_2 : Checked 2 := by
  refine checked_from_values 2
    (P3_7_1.checked (bank 2) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 45424332520) (y := 296921840000) rfl rfl (by decide) (by decide)
private theorem moment_3 : momentEstimate 172 38 = 25559185 := by
  refine moment_from_blocks
    [(128,19318585),(82,6240600)] ?_ rfl rfl
  exact ⟨rfl,rfl,True.intro⟩
private theorem checked_3 : Checked 3 := by
  refine checked_from_values 3
    (P3_7_1.checked (bank 3) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_3)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 38739721220) (y := 389499003070) rfl rfl (by decide) (by decide)
private theorem moment_4 : momentEstimate 164 36 = 21071762 := by
  refine moment_from_blocks
    [(128,16874923),(72,4196839)] ?_ rfl rfl
  exact ⟨rfl,rfl,True.intro⟩
private theorem checked_4 : Checked 4 := by
  refine checked_from_values 4
    (P3_7_1.checked (bank 4) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_4)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 4668194776) (y := 508683911040) rfl rfl (by decide) (by decide)
private theorem moment_5 : momentEstimate 177 39 = 28566713 := by
  refine moment_from_blocks
    [(128,20817690),(88,7749023)] ?_ rfl rfl
  exact ⟨rfl,rfl,True.intro⟩
private theorem checked_5 : Checked 5 := by
  refine checked_from_values 5
    (P3_7_1.checked (bank 5) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_5)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 19243192976) (y := 697293054500) rfl rfl (by decide) (by decide)
private theorem moment_6 : momentEstimate 219 48 = 66089082 := by
  refine moment_from_blocks
    [(128,34759620),(128,31294933),(11,34529)] ?_ rfl rfl
  exact ⟨rfl,rfl,rfl,True.intro⟩
private theorem checked_6 : Checked 6 := by
  refine checked_from_values 6
    (P3_7_1.checked (bank 6) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_6)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 297300486056) (y := 1485042700850) rfl rfl (by decide) (by decide)
private theorem moment_7 : momentEstimate 247 54 = 106278128 := by
  refine moment_from_blocks
    [(128,44971630),(128,59409708),(45,1896790)] ?_ rfl rfl
  exact ⟨rfl,rfl,rfl,True.intro⟩
private theorem checked_7 : Checked 7 := by
  refine checked_from_values 7
    (P3_7_1.checked (bank 7) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_7)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 216918156147) (y := 2721486326790) rfl rfl (by decide) (by decide)
private theorem moment_8 : momentEstimate 297 67 = 226287616 := by
  refine moment_from_blocks
    [(128,65190835),(128,134418307),(108,26678474)] ?_ rfl rfl
  exact ⟨rfl,rfl,rfl,True.intro⟩
private theorem checked_8 : Checked 8 := by
  refine checked_from_values 8
    (P3_7_1.checked (bank 8) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_8)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 180054171528) (y := 9016997781960) rfl rfl (by decide) (by decide)
private theorem moment_9 : momentEstimate 247 55 = 107778015 := by
  refine moment_from_blocks
    [(128,45360574),(128,60399763),(46,2017678)] ?_ rfl rfl
  exact ⟨rfl,rfl,rfl,True.intro⟩
private theorem checked_9 : Checked 9 := by
  refine checked_from_values 9
    (P3_7_1.checked (bank 9) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_9)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 425776215186) (y := 2895778916640) rfl rfl (by decide) (by decide)
private theorem moment_10 : momentEstimate 347 78 = 418829988 := by
  refine moment_from_blocks
    [(128,85234680),(128,227560448),(128,103935818),(41,2099042)] ?_ rfl rfl
  exact ⟨rfl,rfl,rfl,rfl,True.intro⟩
private theorem checked_10 : Checked 10 := by
  refine checked_from_values 10
    (P3_7_1.checked (bank 10) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_10)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 1185266248188) (y := 18152762832160) rfl rfl (by decide) (by decide)
private theorem moment_11 : momentEstimate 524 119 = 2177690453 := by
  refine moment_from_blocks
    [(128,153341750),(128,658287360),(128,798862080),(128,477441955),(128,89753646),(3,3662)] ?_ rfl rfl
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩
private theorem checked_11 : Checked 11 := by
  refine checked_from_values 11
    (P3_7_1.checked (bank 11) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_11)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 9823168495924) (y := 93350624269160) rfl rfl (by decide) (by decide)
private theorem moment_12 : momentEstimate 478 108 = 1504282153 := by
  refine moment_from_blocks
    [(128,136459825),(128,534570880),(128,570357888),(128,246975702),(74,15917858)] ?_ rfl rfl
  exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩
private theorem checked_12 : Checked 12 := by
  refine checked_from_values 12
    (P3_7_1.checked (bank 12) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_12)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 5666047301100) (y := 79843204090459) rfl rfl (by decide) (by decide)
private theorem moment_13 : momentEstimate 651 148 = 5176394869 := by
  refine moment_from_blocks
    [(128,198825120),(128,1013136261),(128,1532425664),(128,1427478906),(128,805738851),(128,196970451),(31,1819616)] ?_ rfl rfl
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩
private theorem checked_13 : Checked 13 := by
  refine checked_from_values 13
    (P3_7_1.checked (bank 13) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_13)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 14911338072722) (y := 292832097713812) rfl rfl (by decide) (by decide)
private theorem moment_14 : momentEstimate 1038 236 = 33302514887 := by
  refine moment_from_blocks
    [(128,337278240),(128,2057177553),(128,4372358016),(128,5878965120),(128,6391522176),(128,5910029184),(128,4481522406),(128,2652304705),(128,1067311419),(122,154046068)] ?_ rfl rfl
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩
private theorem checked_14 : Checked 14 := by
  refine checked_from_values 14
    (P3_7_1.checked (bank 14) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_14)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 118833819505000) (y := 2404987697168555) rfl rfl (by decide) (by decide)
private theorem moment_15 : momentEstimate 1000 227 = 28660654832 := by
  refine moment_from_blocks
    [(128,323683360),(128,1961263575),(128,4071116928),(128,5361750144),(128,5696082048),(128,5074112640),(128,3602477140),(128,1924849303),(128,609309184),(75,36010510)] ?_ rfl rfl
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩
private theorem checked_15 : Checked 15 := by
  refine checked_from_values 15
    (P3_7_1.checked (bank 15) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_15)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 111384553979680) (y := 2799099570337160) rfl rfl (by decide) (by decide)
private theorem moment_16 : momentEstimate 1401 318 = 110150758881 := by
  refine moment_from_blocks
    [(128,467145120),(128,2955305376),(128,7120936534),(128,11215447936),(128,14016849792),(128,15480268672),(128,15605704576),(128,14393157504),(128,11866159893),(128,8558093849),(128,5277857273),(128,2505173440),(128,667990464),(55,20668452)] ?_ rfl rfl
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩
private theorem checked_16 : Checked 16 := by
  refine checked_from_values 16
    (P3_7_1.checked (bank 16) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_16)
    (by decide) (by unfold WidthGuard; decide +kernel)
    (x := 254959084826040) (y := 10579378014995976) rfl rfl (by decide) (by decide)
theorem checked (i : Fin 17) : Checked i := by
  fin_cases i
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
theorem shape_guards (i : Fin 17) :
    0<(bank i).shape.J ∧ (bank i).shape.J≤(bank i).shape.B ∧
      (bank i).shape.B<K1.p ∧ (bank i).shape.U<K1.p ∧ (bank i).shape.m*179818<K1.p := by
  fin_cases i <;> decide +kernel
theorem free_width {h : ℕ} (lo : 2359≤h) (hi : h≤33579) (i : Fin 17) :
    WidthGuard (bank i) 179818 h (reserve i) :=
  HelperSource.width_at_height _ _ 2359 _ _ lo (by omega)
    (checked i).reserve_ok (checked i).width_first
theorem cutoff_fit {h : ℕ} (lo : 2359≤h) (hi : h≤33579) (i : Fin 17) :
    cutoff h i+2*h*(reserve i)<(bank i).shape.m*179818 :=
  buffered_fit _ _ _ _ (free_width lo hi i)
theorem free_rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2359≤h) (hi : h≤33579) (i : Fin 17) :
    ∃ P ∈ evaluated Crt word (bank i).shape (cutoff h i), P≠0 := by
  have c := checked i
  exact nonzero_row Crt word (bank i) 179818 (reserve i) (by omega) (by omega) c.debit_ok
    (free_width lo hi i) (rawGain_positive _ _ 2359 _ _ lo (by omega) c.first c.next)
end Lower6960.FreeSource

end Merged_R6960FreeSource6960

end Merged_R6960FreeSource6960

-- merged module R6966ProofFarSourceArithmetic
section Merged_R6966ProofFarSourceArithmetic

set_option Elab.async true

namespace Research6966.FarSourceArithmetic
open Finset
open K1_14 (Shape slots)
open K1_14_4 (shapeSum_swap)
open Lower6960.HelperSource (phaseLayer compressedPhase column_eq gain_eq_compressed surplus WidthGuard)
open HelperWindowPrefix (volume volume_eq_shapeSum)
open HelperWindowGrouping (sumCount sumCount_eq)
set_option maxHeartbeats 1000000

abbrev agreement : ℕ := 179769
abbrev firstHeight : ℕ := 2500
abbrev heightCap : ℕ := 33677

def fastLayer (s : Shape) (A h r d c v δ i : ℕ) : ℕ :=
  let j := (i+δ)*d
  let used := (i+δ)*c
  let step := 131071-h
  if j≤s.J ∧ used+j≤s.B then
    slots s.U ((i+δ)*v)*
      volume (s.m*A-2*h*(r+i)-(step-1)*j) (s.B-used-j) (s.J-j) step
  else 0

theorem fastLayer_eq (s : Shape) (A h r d c v δ i : ℕ) (narrow : s.J<131071-h) :
    fastLayer s A h r d c v δ i = phaseLayer s A h r d c v δ i := by
  unfold fastLayer phaseLayer
  dsimp only
  rw [P1_7_1_3.evaluate_eq]
  simp_rw [column_eq]
  let j := (i+δ)*d
  let used := (i+δ)*c
  let step := 131071-h
  let stop := s.m*A-2*h*(r+i)-(step-1)*j
  let B := s.B-used-j
  let J := s.J-j
  let box : Shape := ⟨s.m,B,J,s.U⟩
  change (if j≤s.J ∧ used+j≤s.B then slots s.U ((i+δ)*v)*volume stop B J step else 0) =
    slots s.U ((i+δ)*v)*
      ∑ a ∈ range (s.J+1-j), ∑ q ∈ Ico (j+a) (s.B+1-used),
        (s.m*A+(j+a)-q*step-2*h*(r+i))
  by_cases room : j≤s.J ∧ used+j≤s.B
  · rw [ite_eq_left room]
    have nw : box.J<step := (Nat.sub_le _ _).trans_lt narrow
    rw [show volume stop B J step = _ from volume_eq_shapeSum box stop step nw,
      ← shapeSum_swap box, show s.J+1-j=J+1 by dsimp only [J];omega]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
    have lengths : s.B+1-used-(j+a)=B+1-a := by dsimp only [B];omega
    rw [lengths]
    apply sum_congr rfl
    intro t _
    have pos : 1≤step := (Nat.zero_le _).trans_lt narrow
    have fixed : (step-1)*j+j=j*step := by
      have eq := congrArg (·*j) (Nat.sub_add_cancel pos : step-1+1=step)
      rwa [Nat.add_mul,Nat.one_mul,Nat.mul_comm step j] at eq
    have pays : a≤(a+t)*step := by
      exact (Nat.le_add_right a t).trans (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a+t) pos)
    have product : (j+a+t)*step=j*step+(a+t)*step := by
      rw [Nat.add_assoc,Nat.add_mul]
    change stop+a-step*(a+t) = s.m*A+(j+a)-(j+a+t)*step-2*h*(r+i)
    rw [Nat.mul_comm step (a+t), product]
    dsimp only [stop]
    omega
  · rw [ite_eq_right room]
    symm
    apply mul_eq_zero.mpr
    right
    by_cases enough : j≤s.J
    · have large : s.B+1-used≤j := by omega
      apply sum_eq_zero
      intro a _
      rw [sum_Ico_eq_sum_range, show s.B+1-used-(j+a)=0 by omega, range_zero, sum_empty]
    · rw [show s.J+1-j=0 by omega,range_zero,sum_empty]

def fastPhase (s : Shape) (A h r d c v δ : ℕ) : ℕ :=
  sumCount (fastLayer s A h r d c v δ) (s.J/d+1)

theorem fastPhase_eq (s : Shape) (A h r d c v δ : ℕ) (narrow : s.J<131071-h) :
    fastPhase s A h r d c v δ = compressedPhase s A h r d c v δ := by
  unfold fastPhase compressedPhase
  rw [sumCount_eq,P1_7_1_3.evaluate_eq]
  exact sum_congr rfl (fun i _=>fastLayer_eq s A h r d c v δ i narrow)

structure Request where
  bank : P1_7.Bank
  reserve : ℕ
  slope : ℕ
  excess : ℕ
  seed : ℕ

def value (q : Request) (h : ℕ) : ℤ :=
  (fastPhase q.bank.shape agreement h q.reserve q.slope q.excess q.seed 0-
    fastPhase q.bank.shape agreement h q.reserve q.slope q.excess q.seed 1 : ℕ) -
      (P1_7.debit h q.bank : ℤ)

theorem value_eq (q : Request) (h : ℕ) (pos : 0<q.slope) (narrow : q.bank.shape.J<131071-h) :
    value q h=surplus q.bank agreement h q.reserve q.slope q.excess q.seed := by
  unfold value surplus
  rw [gain_eq_compressed _ _ _ _ _ _ _ pos,fastPhase_eq _ _ _ _ _ _ _ _ narrow,fastPhase_eq _ _ _ _ _ _ _ _ narrow]

structure Checked (q : Request) : Prop where
  rank : P3_7_1.BankOK q.bank
  width : WidthGuard q.bank agreement firstHeight q.reserve
  reserve_fit : 2*q.reserve≤q.bank.shape.B
  positive_slope : 0<q.slope
  narrow : q.bank.shape.J<131071-(firstHeight+1)
  positive : 0<value q firstHeight
  increases : value q firstHeight≤value q (firstHeight+1)

theorem Checked.window {q : Request} (cert : Checked q) {h : ℕ} (lo : firstHeight≤h) (hi : h≤heightCap) :
    WidthGuard q.bank agreement h q.reserve :=
  Lower6960.HelperSource.width_at_height _ _ _ _ _ lo (hi.trans (by decide)) cert.reserve_fit cert.width

theorem Checked.gain {q : Request} (cert : Checked q) {h : ℕ} (lo : firstHeight≤h) (hi : h≤heightCap) :
    P1_7.debit h q.bank<Lower6960.HelperSource.gain q.bank.shape agreement h q.reserve q.slope q.excess q.seed := by
  have earlier := cert.narrow.trans_le (Nat.sub_le_sub_left (Nat.le_succ firstHeight) _)
  have pos := cert.positive
  have next := cert.increases
  rw [value_eq _ _ cert.positive_slope earlier] at pos
  rw [value_eq _ _ cert.positive_slope earlier,value_eq _ _ cert.positive_slope cert.narrow] at next
  exact Lower6960.HelperSource.surplus_positive _ _ _ _ _ _ _ _ lo (hi.trans (by decide)) pos next

end Research6966.FarSourceArithmetic

end Merged_R6966ProofFarSourceArithmetic

-- merged module Z6970CompactRankBlocks
section Merged_Z6970CompactRankBlocks

set_option Elab.async true
set_option autoImplicit false

namespace CompactRank6970

open P1_7_1_3 (evaluate evaluate_append)

def Checked (f : ℕ → ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | start, (length, subtotal) :: rest =>
    evaluate (fun i => f (start+i)) length = subtotal ∧ Checked f (start+length) rest

private theorem sum_checked (f : ℕ → ℕ) (blocks : List (ℕ × ℕ)) (start : ℕ)
    (checked : Checked f start blocks) :
    evaluate (fun i => f (start+i)) (blocks.map Prod.fst).sum = (blocks.map Prod.snd).sum := by
  induction blocks generalizing start with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨length,total⟩ := head
    have tail : evaluate (fun i => f (start+(length+i))) (rest.map Prod.fst).sum =
        (rest.map Prod.snd).sum := by
      simpa only [Nat.add_assoc] using ih (start+length) checked.2
    change evaluate (fun i => f (start+i)) (length+(rest.map Prod.fst).sum) =
      total+(rest.map Prod.snd).sum
    exact evaluate_append checked.1 tail rfl rfl

theorem from_blocks {f : ℕ → ℕ} {start length total : ℕ} (blocks : List (ℕ × ℕ))
    (checked : Checked f start blocks)
    (size : (blocks.map Prod.fst).sum = length)
    (amount : (blocks.map Prod.snd).sum = total) :
    evaluate (fun i => f (start+i)) length = total := by
  rw [← size, ← amount]
  exact sum_checked f blocks start checked

end CompactRank6970

end Merged_Z6970CompactRankBlocks

-- merged module R6960RescueSourceReceipt1
section Merged_R6960RescueSourceReceipt1

set_option Elab.async true

-- merged module R6960RescueSourceReceipt0
section Merged_R6960RescueSourceReceipt0

-- merged module R6960RescueSourceArithmetic
section Merged_R6960RescueSourceArithmetic
set_option Elab.async true
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Lower6960.RescueSource
open Finset
open K1_14 (Shape slots)
open P1_7_6 (Quad intervalProduct intervalProduct_eq)
open P1_7_1_3 (evaluate evaluate_eq)
open HelperSource (column column_eq phaseLayer compressedPhase)
open K1_14_2_1 (twice_sum_linear)
def triangularWidth (C D L H U : ℕ) : ℤ :=
  intervalProduct (Quad.ofLines U (-1) (2*(C : ℤ)-D*((U : ℤ)-1)) (2-(D : ℤ)))
    ⟨1,0,0⟩ L (min H U)
private theorem twice_width_row (C D j U : ℕ) (hj : j≤U) :
    2*(∑ q ∈ Ico j U, ((C : ℤ)+j-D*(q : ℤ))) =
      ((U : ℤ)-j)*(2*C-D*((U : ℤ)-1)+(2-(D : ℤ))*j) := by
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.cast_add]
  have he (a : ℕ) : (C : ℤ)+j-D*((j : ℤ)+a) = ((C : ℤ)+j-D*(j : ℤ))+(-(D : ℤ))*a := by ring
  simp_rw [he, twice_sum_linear, Nat.cast_sub hj]
  ring
private theorem triangularWidth_eq (C D L H U : ℕ) :
    triangularWidth C D L H U =
      120*(∑ j ∈ Ico L H, ∑ q ∈ Ico j U, ((C : ℤ)+j-D*(q : ℤ))) := by
  unfold triangularWidth
  rw [← intervalProduct_eq]
  have hs : (Ico L (min H U)) ⊆ Ico L H := fun j hj =>
    mem_Ico.mpr ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2.trans_le (min_le_left _ _)⟩
  rw [← sum_subset hs (f := fun j => ∑ q ∈ Ico j U, ((C : ℤ)+j-D*(q : ℤ))) (by
    intro j hj hnot
    have hU : U≤j := by
      simp only [mem_Ico, lt_min_iff] at hj hnot
      omega
    rw [Ico_eq_empty_of_le hU, sum_empty])]
  have hr :
      (∑ j ∈ Ico L (min H U),
        (Quad.ofLines U (-1) (2*(C : ℤ)-D*((U : ℤ)-1)) (2-(D : ℤ))).eval ↑j *
          (⟨1,0,0⟩ : Quad).eval ↑j) =
      ∑ j ∈ Ico L (min H U), 2*(∑ q ∈ Ico j U, ((C : ℤ)+j-D*(q : ℤ))) := by
    apply sum_congr rfl
    intro j hj
    have hu := (mem_Ico.mp hj).2.trans_le (min_le_right H U)
    rw [twice_width_row C D j U hu.le, Quad.eval_ofLines]
    simp [Quad.eval, sub_eq_add_neg]
  rw [hr, ← mul_sum]
  ring
private theorem division_split (C D j : ℕ) (hd : 0<D) (hj : j<D) :
    (C-1+j)/D =
      if j < D-(C-1)%D then (C-1)/D else (C-1)/D+1 := by
  let a := (C-1)/D
  let b := (C-1)%D
  have hb : b<D := Nat.mod_lt _ hd
  have he : b+D*a=C-1 := Nat.mod_add_div _ _
  change (C-1+j)/D = if j < D-b then a else a+1
  by_cases ht : j<D-b
  · rw [ite_eq_left ht]
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hd).2
      change C-1+j < (a+1)*D
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a D]
      omega
    · apply (Nat.le_div_iff_mul_le hd).2
      rw [Nat.mul_comm a D]
      omega
  · rw [ite_eq_right ht]
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hd).2
      change C-1+j < (a+2)*D
      rw [Nat.add_mul, Nat.mul_comm a D, Nat.two_mul]
      omega
    · apply (Nat.le_div_iff_mul_le hd).2
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a D]
      omega
private theorem clipped_column (C D j R : ℕ) (hc : 0<C) (hd : 0<D) :
    ((∑ q ∈ Ico j R, (C+j-q*D) : ℕ) : ℤ) =
      ∑ q ∈ Ico j (min R ((C-1+j)/D+1)), ((C : ℤ)+j-D*(q : ℤ)) := by
  have hs : Ico j (min R ((C-1+j)/D+1)) ⊆ Ico j R := fun q hq =>
    mem_Ico.mpr ⟨(mem_Ico.mp hq).1, (mem_Ico.mp hq).2.trans_le (min_le_left _ _)⟩
  have hw (q : ℕ) : q<(C-1+j)/D+1 ↔ q*D<C+j := by
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd]
    omega
  rw [← sum_subset hs (f := fun q => C+j-q*D) (by
    intro q hq hn
    have hless : ¬ q < (C-1+j)/D+1 := by
      intro h
      exact hn (mem_Ico.mpr ⟨(mem_Ico.mp hq).1, lt_min ((mem_Ico.mp hq).2) h⟩)
    exact Nat.sub_eq_zero_of_le (by have := mt (hw q).mpr hless; omega))]
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro q hq
  have hq' := (hw q).1 ((mem_Ico.mp hq).2.trans_le (min_le_right _ _))
  rw [Nat.cast_sub hq'.le]
  push_cast
  ring
private theorem sum_split (L H T : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ Ico L H, f j) =
      (∑ j ∈ Ico L (min H T), f j) + ∑ j ∈ Ico (max L T) H, f j := by
  have hl : (Ico L H).filter (· < T) = Ico L (min H T) := by
    ext j
    simp only [mem_filter, mem_Ico, lt_min_iff]
    tauto
  have hr : (Ico L H).filter (fun j => ¬ j < T) = Ico (max L T) H := by
    ext j
    simp only [mem_filter, mem_Ico, max_le_iff, not_lt]
    tauto
  rw [← hl, ← hr, sum_filter_add_sum_filter_not]
def layerWidth (C D L H R : ℕ) : ℤ :=
  let a := (C-1)/D+1
  let T := D-(C-1)%D
  triangularWidth C D L (min H T) (min R a) +
    triangularWidth C D (max L T) H (min R (a+1))
theorem layerWidth_eq (C D L H R : ℕ) (hc : 0<C) (hd : 0<D) (hH : H≤D) :
    layerWidth C D L H R =
      120*((∑ j ∈ Ico L H, ∑ q ∈ Ico j R, (C+j-q*D) : ℕ) : ℤ) := by
  unfold layerWidth
  simp only [triangularWidth_eq, Nat.cast_sum, clipped_column C D _ R hc hd, ← mul_add]
  congr 1
  let a := (C-1)/D+1
  let T := D-(C-1)%D
  rw [sum_split L H T]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have hj' := (mem_Ico.mp hj).2
    have ht : j<T := hj'.trans_le (min_le_right _ _)
    have hD : j<D := hj'.trans_le ((min_le_left _ _).trans hH)
    rw [division_split C D j hd hD, ite_eq_left ht]
  · apply sum_congr rfl
    intro j hj
    have ht : ¬ j<T := not_lt_of_ge ((le_max_right _ _).trans (mem_Ico.mp hj).1)
    have hD : j<D := (mem_Ico.mp hj).2.trans_le hH
    rw [division_split C D j hd hD, ite_eq_right ht]
def fastLayer (s : Shape) (A h r d c v δ i : ℕ) : ℕ :=
  slots s.U ((i+δ)*v) *
    ((layerWidth (s.m*A-2*h*(r+i)) (131071-h) ((i+δ)*d) (s.J+1) (s.B+1-(i+δ)*c)).toNat / 120)
theorem fastLayer_eq (s : Shape) (A h r d c v δ i : ℕ)
    (hJ : s.J<131071-h) (hi : 2*h*(r+i)<s.m*A) :
    fastLayer s A h r d c v δ i = phaseLayer s A h r d c v δ i := by
  unfold fastLayer phaseLayer
  rw [evaluate_eq, ← sum_Ico_eq_sum_range,
    layerWidth_eq _ _ _ _ _ (by omega) (by omega) (by omega)]
  have hc (n : ℕ) : (120*(n : ℤ)).toNat/120 = n := by
    have he : (120 : ℤ)*(n : ℤ) = ((120*n : ℕ) : ℤ) :=
      (Nat.cast_mul (α := ℤ) 120 n).symm
    rw [he, Int.toNat_natCast, Nat.mul_div_cancel_left _ (by decide)]
  rw [hc]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [column_eq]
  apply sum_congr rfl
  intro q _
  omega
def fastPhase (s : Shape) (A h r d c v δ : ℕ) : ℕ :=
  evaluate (fastLayer s A h r d c v δ) (s.J/d+1)
theorem fastPhase_eq (s : Shape) (A h r d c v δ : ℕ)
    (hJ : s.J<131071-h) (hi : 2*h*(r+s.J/d)<s.m*A) :
    fastPhase s A h r d c v δ = compressedPhase s A h r d c v δ := by
  unfold fastPhase compressedPhase
  simp only [evaluate_eq]
  apply sum_congr rfl
  intro i hi'
  have hle : i≤s.J/d := Nat.le_of_lt_succ (mem_range.mp hi')
  exact fastLayer_eq s A h r d c v δ i hJ
    ((Nat.mul_le_mul_left (2*h) (Nat.add_le_add_left hle r)).trans_lt hi)
end Lower6960.RescueSource

end Merged_R6960RescueSourceArithmetic

-- merged module R6960RescueSource
section Merged_R6960RescueSource

set_option Elab.async true
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

namespace Lower6960.RescueSource
open K1_14 (Jet L)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree jetDegree)
open P1_7 (Bank debit)
open P1_7_1_3 (evaluate evaluate_append)
open HelperSource (WidthGuard cutoffCount surplus)

namespace MiscFast
open P1_7_6 (Quad intervalProduct prefixProduct)

def kmin (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
def kmax (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

theorem cond_ble {α : Type} (a b : ℕ) (x y : α) :
    cond (Nat.ble a b) x y = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · simp [Nat.ble_eq_true_of_le h, h]
  · have hf : Nat.ble a b = false :=
      Bool.eq_false_iff.mpr (fun h' => h (Nat.le_of_ble_eq_true h'))
    simp [hf, h]
theorem cond_blt {α : Type} (a b : ℕ) (x y : α) :
    cond (Nat.blt a b) x y = if a < b then x else y := by
  by_cases h : a < b
  · simp [Nat.blt_eq, h]
  · have hf : Nat.blt a b = false := by
      cases e : Nat.blt a b
      · rfl
      · exact absurd (Nat.blt_eq.mp e) h
    simp [hf, h]
theorem kmin_eq (a b : ℕ) : kmin a b = min a b := by
  simp only [kmin, cond_ble, Nat.min_def]
theorem kmax_eq (a b : ℕ) : kmax a b = max a b := by
  simp only [kmax, cond_ble, Nat.max_def]

/-- prefix product against `⟨1,0,0⟩` with Int primitives only (Horner form). -/
def kP (p0 p1 p2 : ℤ) (n : ℕ) : ℤ :=
  let x := Int.ofNat n
  let y := Int.sub x (Int.ofNat 1)
  Int.mul (Int.mul (Int.ofNat 10) x)
    (Int.add (Int.mul (Int.ofNat 6) p0)
      (Int.mul y (Int.add (Int.mul (Int.ofNat 3) p1) (Int.mul (Int.sub (Int.mul (Int.ofNat 2) x) (Int.ofNat 1)) p2))))

theorem kP_op (p0 p1 p2 : ℤ) (n : ℕ) : kP p0 p1 p2 n =
    10*(n:ℤ)*(6*p0 + ((n:ℤ)-1)*(3*p1 + (2*(n:ℤ)-1)*p2)) := rfl

theorem kP_eq (p : Quad) (n : ℕ) : kP p.constant p.linear p.square n = prefixProduct p ⟨1,0,0⟩ n := by
  rw [kP_op]
  simp only [prefixProduct]
  ring

def kTW (C D L H U : ℕ) : ℤ :=
  let Ui := Int.ofNat U
  let z := Int.sub (Int.mul (Int.ofNat 2) (Int.ofNat C)) (Int.mul (Int.ofNat D) (Int.sub Ui (Int.ofNat 1)))
  let w := Int.sub (Int.ofNat 2) (Int.ofNat D)
  let p0 := Int.mul Ui z
  let p1 := Int.add (Int.mul Ui w) (Int.mul (Int.negSucc 0) z)
  let p2 := Int.mul (Int.negSucc 0) w
  let R := kmin H U
  cond (Nat.blt L R) (Int.sub (kP p0 p1 p2 R) (kP p0 p1 p2 L)) (Int.ofNat 0)

theorem kTW_eq (C D L H U : ℕ) : kTW C D L H U = triangularWidth C D L H U := by
  unfold triangularWidth intervalProduct
  have key := fun n => kP_eq (Quad.ofLines (U:ℤ) (-1) (2*(C : ℤ)-D*((U : ℤ)-1)) (2-(D : ℤ))) n
  simp only [Quad.ofLines] at key
  have e : kTW C D L H U = cond (Nat.blt L (kmin H U))
      (kP (↑U * (2 * ↑C - ↑D * (↑U - 1))) (↑U * (2 - ↑D) + -1 * (2 * ↑C - ↑D * (↑U - 1))) (-1 * (2 - ↑D)) (kmin H U) -
       kP (↑U * (2 * ↑C - ↑D * (↑U - 1))) (↑U * (2 - ↑D) + -1 * (2 * ↑C - ↑D * (↑U - 1))) (-1 * (2 - ↑D)) L) 0 := rfl
  rw [e, cond_blt, kmin_eq, key, key]
  rfl


def kLW (C D L H R : ℕ) : ℤ :=
  let a := Nat.add (Nat.div (Nat.sub C 1) D) 1
  let T := Nat.sub D (Nat.mod (Nat.sub C 1) D)
  Int.add (kTW C D L (kmin H T) (kmin R a)) (kTW C D (kmax L T) H (kmin R (Nat.add a 1)))

theorem kLW_eq (C D L H R : ℕ) : kLW C D L H R = layerWidth C D L H R := by
  unfold kLW layerWidth
  simp only [kTW_eq, kmin_eq, kmax_eq]
  rfl

def kTri (n : ℕ) : ℕ := Nat.div (Nat.mul (Nat.add n 1) (Nat.add n 2)) 2
def kSlots (U spent : ℕ) : ℕ := cond (Nat.ble spent U) (kTri (Nat.sub U spent)) 0

theorem kSlots_eq (U spent : ℕ) : kSlots U spent = K1_14.slots U spent := by
  unfold kSlots K1_14.slots K1_14.triangle kTri
  rw [cond_ble]
  rfl

def kLayer (U m J B A h r d c v δ i : ℕ) : ℕ :=
  Nat.mul (kSlots U (Nat.mul (Nat.add i δ) v))
    (Nat.div (Int.toNat (kLW (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 h) (Nat.add r i))) (Nat.sub 131071 h)
      (Nat.mul (Nat.add i δ) d) (Nat.add J 1) (Nat.sub (Nat.add B 1) (Nat.mul (Nat.add i δ) c)))) 120)

theorem kLayer_eq (s : K1_14.Shape) (A h r d c v δ i : ℕ) :
    kLayer s.U s.m s.J s.B A h r d c v δ i = fastLayer s A h r d c v δ i := by
  unfold kLayer fastLayer
  rw [kLW_eq, kSlots_eq]
  rfl

/-- sum of `kLayer` over a block, via `Nat.rec`. -/
def kBlock (U m J B A h r d c v δ start : ℕ) (len : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.add acc (kLayer U m J B A h r d c v δ (Nat.add start i))) len


theorem kBlock_eq (s : K1_14.Shape) (A h r d c v δ start len : ℕ) :
    kBlock s.U s.m s.J s.B A h r d c v δ start len =
      P1_7_1_3.evaluate (fun i => fastLayer s A h r d c v δ (start+i)) len := by
  induction len with
  | zero => rfl
  | succ n ih =>
    show Nat.add (kBlock s.U s.m s.J s.B A h r d c v δ start n) (kLayer s.U s.m s.J s.B A h r d c v δ (Nat.add start n)) = _
    rw [ih, kLayer_eq]
    rfl

def kCheck (U m J B A h r d c v δ : ℕ) (blocks : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun hd _ ih start => Bool.and (Nat.beq (kBlock U m J B A h r d c v δ start hd.1) hd.2) (ih (Nat.add start hd.1))) blocks

theorem kCheck_sound (s : K1_14.Shape) (A h r d c v δ : ℕ) (blocks : List (ℕ × ℕ)) :
    ∀ start, kCheck s.U s.m s.J s.B A h r d c v δ blocks start = true →
      CompactRank6970.Checked (fastLayer s A h r d c v δ) start blocks := by
  induction blocks with
  | nil => intro start _; trivial
  | cons hd rest ih =>
    intro start hk
    have hk' : Bool.and (Nat.beq (kBlock s.U s.m s.J s.B A h r d c v δ start hd.1) hd.2)
        (kCheck s.U s.m s.J s.B A h r d c v δ rest (Nat.add start hd.1)) = true := hk
    rw [Bool.and_eq_true] at hk'
    refine ⟨?_, ih _ hk'.2⟩
    have := Nat.eq_of_beq_eq_true hk'.1
    rw [kBlock_eq] at this
    exact this

theorem from_k {s : K1_14.Shape} {A h r d c v δ start length total : ℕ} (blocks : List (ℕ × ℕ))
    (checked : kCheck s.U s.m s.J s.B A h r d c v δ blocks start = true)
    (size : (blocks.map Prod.fst).sum = length)
    (amount : (blocks.map Prod.snd).sum = total) :
    P1_7_1_3.evaluate (fun i => fastLayer s A h r d c v δ (start+i)) length = total :=
  CompactRank6970.from_blocks blocks (kCheck_sound s A h r d c v δ blocks start checked) size amount

end MiscFast

def phaseBlock (f : ℕ→ℕ) (start len : ℕ) : ℕ :=
  evaluate (fun i => f (start+i)) len


theorem phase_of_block {s : K1_14.Shape} {A h r d c v δ n z : ℕ}
    (len : s.J/d+1=n) (block : phaseBlock (fastLayer s A h r d c v δ) 0 n=z) :
    fastPhase s A h r d c v δ=z := by
  unfold fastPhase
  rw [len]
  simpa only [phaseBlock, Nat.zero_add] using block

def fastSurplus (t : Bank) (h r c v : ℕ) : ℤ :=
  (fastPhase t.shape 179818 h r 1 c v 0 - fastPhase t.shape 179818 h r 1 c v 1 : ℕ) -
    (debit h t : ℤ)

theorem fastSurplus_eq (t : Bank) (h r c v : ℕ)
    (hJ : t.shape.J<131071-h) (hshift : 2*h*(r+t.shape.J)<t.shape.m*179818) :
    fastSurplus t h r c v = surplus t 179818 h r 1 c v := by
  unfold fastSurplus surplus
  rw [fastPhase_eq _ _ _ _ _ _ _ _ hJ (by simpa using hshift),
    fastPhase_eq _ _ _ _ _ _ _ _ hJ (by simpa using hshift),
    HelperSource.gain_eq_compressed _ _ _ _ _ _ _ (by decide)]

structure Checked (t : Bank) (r c v : ℕ) : Prop where
  bank_ok : P3_7_1.BankOK t
  seed_ok : t.shape.U<K1.p
  reserve_ok : 2*r≤t.shape.B
  width_first : WidthGuard t 179818 2359 r
  first : 0<surplus t 179818 2359 r 1 c v
  next : surplus t 179818 2359 r 1 c v ≤ surplus t 179818 2360 r 1 c v

theorem checked_from_values (t : Bank) (r c v : ℕ) (hb : P3_7_1.BankOK t)
    (seed : t.shape.U<K1.p) (reserve : 2*r≤t.shape.B) (width : WidthGuard t 179818 2359 r)
    (slope : t.shape.J<131071-2360) (shift : 2*2360*(r+t.shape.J)<t.shape.m*179818)
    {a b x y : ℕ} (a0 : fastPhase t.shape 179818 2359 r 1 c v 0 = a)
    (a1 : fastPhase t.shape 179818 2359 r 1 c v 1 = b)
    (b0 : fastPhase t.shape 179818 2360 r 1 c v 0 = x)
    (b1 : fastPhase t.shape 179818 2360 r 1 c v 1 = y)
    (pos : 0<((a-b : ℕ) : ℤ)-(debit 2359 t : ℤ))
    (inc : ((a-b : ℕ) : ℤ)-(debit 2359 t : ℤ) ≤ ((x-y : ℕ) : ℤ)-(debit 2360 t : ℤ)) :
    Checked t r c v := by
  have h1 := fastSurplus_eq t 2359 r c v (by omega)
    ((Nat.mul_le_mul_right (r+t.shape.J) (by decide : 2*2359≤2*2360)).trans_lt shift)
  have h2 := fastSurplus_eq t 2360 r c v slope shift
  unfold fastSurplus at h1 h2
  rw [a0,a1] at h1
  rw [b0,b1] at h2
  refine ⟨hb,seed,reserve,width,?_,?_⟩
  · rwa [← h1]
  · rwa [← h1, ← h2]

def buffered (t : Bank) (h r : ℕ) : ℕ := cutoffCount t.shape 179818 h r-1

theorem Checked.width {t : Bank} {r c v h : ℕ} (cert : Checked t r c v)
    (lo : 2359≤h) (hi : h≤33579) : WidthGuard t 179818 h r :=
  HelperSource.width_at_height t 179818 2359 h r lo (by omega) cert.reserve_ok cert.width_first

theorem Checked.cutoff_fit {t : Bank} {r c v h : ℕ} (cert : Checked t r c v)
    (lo : 2359≤h) (hi : h≤33579) : buffered t h r+2*h*r<t.shape.m*179818 :=
  FreeSource.buffered_fit t 179818 h r (cert.width lo hi)

/-- Only the actual moving prime's lower degree bounds enter avoidance. -/
theorem Checked.avoids {t : Bank} {r c v h : ℕ} (cert : Checked t r c v)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2359≤h) (hi : h≤33579) {G : Jet} (irr : Irreducible G) (seeded : UsesSeed G)
    (slope : 1≤G.natDegree) (seed : v≤seedDegree G) (excess : G.natDegree+c≤jetDegree G) :
    ∃ Q ∈ evaluated Crt word t.shape (buffered t h r), ¬ G∣Q :=
  HelperSource.crt_avoiding_row Crt word t 179818 r 1 c v (by omega) (by omega) (by decide)
    cert.bank_ok.nodes cert.bank_ok.moment.1 cert.bank_ok.moment.2 cert.seed_ok
    (cert.width lo hi)
    (HelperSource.surplus_positive t 179818 2359 h r 1 c v lo (by omega) cert.first cert.next)
    irr seeded slope seed excess

end Lower6960.RescueSource

end Merged_R6960RescueSource

-- merged module R6960RescueSourceSchedule
section Merged_R6960RescueSourceSchedule

set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

namespace Lower6960.RescueSource
open P1_7 (Bank debit)
open P1_7_1_3 (blockEstimate block_append momentEstimate)
open HelperSource (WidthGuard)

abbrev reserve := Lower6960.FreeSource.reserve

private def banks0 : List Bank :=
  [
    ⟨⟨900,1257,266,67442⟩,21654240231424,67643823442⟩,
    ⟨⟨950,1327,281,76127⟩,25475688955904,84031339757⟩,
    ⟨⟨965,1341,282,89004⟩,26453882961920,87154749585⟩,
    ⟨⟨950,1326,281,111283⟩,25475688955904,83828003187⟩,
    ⟨⟨998,1392,291,126942⟩,29207484170240,100699468110⟩,
    ⟨⟨1220,1696,356,108838⟩,53339440021504,222371564601⟩,
    ⟨⟨1302,1817,380,132537⟩,64827042824192,292013331876⟩,
    ⟨⟨1644,2285,480,142137⟩,130442673520640,732176567216⟩,
    ⟨⟨1927,2678,563,212053⟩,210083041509376,1381475727537⟩,
    ⟨⟨1505,2100,439,159685⟩,100029337436160,520524444033⟩,
    ⟨⟨2474,3438,750,239531⟩,457024195788800,3859704881140⟩,
    ⟨⟨3502,4866,1061,326071⟩,1294924103024640,15471861206598⟩,
    ⟨⟨3048,4255,890,327412⟩,830225100570624,8759063388784⟩,
    ⟨⟨4281,5949,1250,393190⟩,2299214724071424,33568648660145⟩,
    ⟨⟨6623,9203,1934,597484⟩,8510639324528640,192177638347017⟩,
    ⟨⟨6624,9204,1934,648549⟩,8513508830085120,192244798810122⟩,
    ⟨⟨9071,12604,2649,806579⟩,21862342000640000,675999454048899⟩
  ]

private def bank0 (i : Fin 17) : Bank := banks0.get ⟨i.val,i.isLt⟩

private def banks1 : List Bank :=
  [
    ⟨⟨900,1257,266,63949⟩,21654240231424,67643823442⟩,
    ⟨⟨950,1327,281,72179⟩,25475688955904,84031339757⟩,
    ⟨⟨965,1341,282,84433⟩,26453882961920,87154749585⟩,
    ⟨⟨950,1326,281,105492⟩,25475688955904,83828003187⟩,
    ⟨⟨998,1392,291,120520⟩,29207484170240,100699468110⟩,
    ⟨⟨1220,1696,356,103277⟩,53339440021504,222371564601⟩,
    ⟨⟨1302,1817,380,125841⟩,64827042824192,292013331876⟩,
    ⟨⟨1644,2285,480,134870⟩,130442673520640,732176567216⟩,
    ⟨⟨1927,2678,563,201192⟩,210083041509376,1381475727537⟩,
    ⟨⟨1505,2100,439,151626⟩,100029337436160,520524444033⟩,
    ⟨⟨2474,3438,750,226270⟩,457024195788800,3859704881140⟩,
    ⟨⟨3502,4866,1061,308049⟩,1294924103024640,15471861206598⟩,
    ⟨⟨3048,4255,890,310905⟩,830225100570624,8759063388784⟩,
    ⟨⟨4281,5949,1250,373111⟩,2299214724071424,33568648660145⟩,
    ⟨⟨6623,9203,1934,566976⟩,8510639324528640,192177638347017⟩,
    ⟨⟨6624,9204,1934,615434⟩,8513508830085120,192244798810122⟩,
    ⟨⟨9071,12604,2649,765394⟩,21862342000640000,675999454048899⟩
  ]

private def bank1 (i : Fin 17) : Bank := banks1.get ⟨i.val,i.isLt⟩

private def banks2 : List Bank :=
  [
    ⟨⟨900,1257,266,46655⟩,21654240231424,67643823442⟩,
    ⟨⟨950,1327,281,52624⟩,25475688955904,84031339757⟩,
    ⟨⟨965,1341,282,61757⟩,26453882961920,87154749585⟩,
    ⟨⟨950,1326,281,76724⟩,25475688955904,83828003187⟩,
    ⟨⟨998,1392,291,88589⟩,29207484170240,100699468110⟩,
    ⟨⟨1220,1696,356,75698⟩,53339440021504,222371564601⟩,
    ⟨⟨1302,1809,380,92866⟩,64827042824192,287901786632⟩,
    ⟨⟨1644,2285,480,98843⟩,130442673520640,732176567216⟩,
    ⟨⟨1927,2678,563,147246⟩,210083041509376,1381475727537⟩,
    ⟨⟨1505,2100,439,111605⟩,100029337436160,520524444033⟩,
    ⟨⟨2474,3438,750,160507⟩,457024195788800,3859704881140⟩,
    ⟨⟨3502,4866,1061,218702⟩,1294924103024640,15471861206598⟩,
    ⟨⟨3048,4235,890,229594⟩,830225100570624,8627387690344⟩,
    ⟨⟨4281,5949,1250,273507⟩,2299214724071424,33568648660145⟩,
    ⟨⟨6623,9203,1934,415662⟩,8510639324528640,192177638347017⟩,
    ⟨⟨6624,9204,1934,451085⟩,8513508830085120,192244798810122⟩,
    ⟨⟨9071,12604,2649,561149⟩,21862342000640000,675999454048899⟩
  ]

private def bank2 (i : Fin 17) : Bank := banks2.get ⟨i.val,i.isLt⟩

private def banks3 : List Bank :=
  [
    ⟨⟨650,907,192,24471⟩,8170644439040,18389221088⟩,
    ⟨⟨700,977,207,26982⟩,10208212418560,24758176234⟩,
    ⟨⟨750,1047,222,29525⟩,12559140782080,32653699308⟩,
    ⟨⟨800,1117,237,32096⟩,15245842841600,42302192650⟩,
    ⟨⟨998,1387,302,33334⟩,30044628975616,102461756220⟩,
    ⟨⟨1220,1696,370,36705⟩,54930349752320,229159736517⟩,
    ⟨⟨1302,1809,395,40914⟩,66768112975872,296724029248⟩,
    ⟨⟨1644,2285,498,48753⟩,134156626165760,753510622290⟩,
    ⟨⟨1927,2678,584,61701⟩,216034207334400,1421525065183⟩,
    ⟨⟨1505,2091,456,47729⟩,102969492373504,528831085877⟩,
    ⟨⟨1953,2726,570,74148⟩,218519657775104,1476869586813⟩,
    ⟨⟨2772,3870,809,103757⟩,624354479308800,5992280745484⟩,
    ⟨⟨3048,4235,924,96943⟩,854327964467200,8883701072242⟩,
    ⟨⟨4281,5949,1297,129168⟩,2364944629104640,34550690014738⟩,
    ⟨⟨6623,9203,2007,198583⟩,8754949968101376,197823002949183⟩,
    ⟨⟨6624,9204,2007,203831⟩,8757908515848192,197892215121891⟩,
    ⟨⟨9071,12604,2749,270589⟩,22490098892800000,695862530200649⟩
  ]

private def bank3 (i : Fin 17) : Bank := banks3.get ⟨i.val,i.isLt⟩

private def bankFamilies : List (Fin 17 → Bank) := [bank0,bank1,bank2,bank3]

def bank (rect : Fin 4) (i : Fin 17) : Bank := bankFamilies.get ⟨rect.val,rect.isLt⟩ i

def excess (rect : Fin 4) : ℕ := ([0,0,0,1] : List ℕ).get ⟨rect.val,rect.isLt⟩

def seed (rect : Fin 4) : ℕ := ([1,2,7,1] : List ℕ).get ⟨rect.val,rect.isLt⟩

def cutoff (h : ℕ) (rect : Fin 4) (i : Fin 17) : ℕ :=
  buffered (bank rect i) h (reserve i)

theorem shape_guards (rect : Fin 4) (i : Fin 17) :
    0<(bank rect i).shape.J ∧ (bank rect i).shape.J≤(bank rect i).shape.B ∧
      (bank rect i).shape.B<K1.p ∧ (bank rect i).shape.U<K1.p ∧
      (bank rect i).shape.m*179818<K1.p := by
  fin_cases rect <;> fin_cases i <;> decide +kernel

end Lower6960.RescueSource

end Merged_R6960RescueSourceSchedule

-- merged module R6960RescueSourceReceipt0
section Merged_R6960RescueSourceReceipt0

set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

namespace Lower6960.RescueSource
open P1_7 (Bank debit)
open P1_7_1_3 (blockEstimate block_append momentEstimate)
open HelperSource (WidthGuard)

theorem moment_907_192 : momentEstimate 907 192 = 18389221088 :=
  MiscMom.moment_of_fast 907 192 _ (by decide +kernel)

theorem moment_1257_266 : momentEstimate 1257 266 = 67643823442 :=
  MiscMom.moment_of_fast 1257 266 _ (by decide +kernel)

private theorem receipt_0_0_2359_0 : fastPhase (bank 0 0).shape 179818 2359 0 1 0 1 0 = 6083513808890213983389710 :=
  phase_of_block (n := 267) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 0).shape) (A := 179818) (h := 2359) (r := 0) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,4574482928578234937401905), (128,1499717384194550763295090), (11,9313496117428282692715)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_0_2359_1 : fastPhase (bank 0 0).shape 179818 2359 0 1 0 1 1 = 6034243767922300586777083 :=
  phase_of_block (n := 267) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 0).shape) (A := 179818) (h := 2359) (r := 0) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,4547748052430614801419229), (128,1478739689166322366628403), (11,7756026325363418729451)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_0_2360_0 : fastPhase (bank 0 0).shape 179818 2360 0 1 0 1 0 = 6083561063400761895430415 :=
  phase_of_block (n := 267) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 0).shape) (A := 179818) (h := 2360) (r := 0) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,4574521374280425386474622), (128,1499726158340633296801470), (11,9313530779703212154323)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_0_2360_1 : fastPhase (bank 0 0).shape 179818 2360 0 1 0 1 1 = 6034290726240279911690214 :=
  phase_of_block (n := 267) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 0).shape) (A := 179818) (h := 2360) (r := 0) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,4547786312076072906133524), (128,1478748358862157641667099), (11,7756055302049363889591)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_0_0 : Checked (bank 0 0) 0 0 1 := by
  refine checked_from_values (bank 0 0) 0 0 1
    (P3_7_1.checked (bank 0 0) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1257_266)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_0_2359_0 receipt_0_0_2359_1 receipt_0_0_2360_0 receipt_0_0_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_1_0_2359_0 : fastPhase (bank 1 0).shape 179818 2359 0 1 0 2 0 = 5454458094285322157665859 :=
  phase_of_block (n := 267) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 0).shape) (A := 179818) (h := 2359) (r := 0) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,4105412086646563950513933), (128,1340743801504935632885347), (11,8302206133822574266579)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_0_2359_1 : fastPhase (bank 1 0).shape 179818 2359 0 1 0 2 1 = 5410158374883212131388611 :=
  phase_of_block (n := 267) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 0).shape) (A := 179818) (h := 2359) (r := 0) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,4081288482773560244086273), (128,1321956194343683339544090), (11,6913697765968547758248)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_0_2360_0 : fastPhase (bank 1 0).shape 179818 2360 0 1 0 2 0 = 5454500477416080114645554 :=
  phase_of_block (n := 267) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 0).shape) (A := 179818) (h := 2360) (r := 0) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,4105446593743614683756607), (128,1340751646640060870709870), (11,8302237032404560179077)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_0_2360_1 : fastPhase (bank 1 0).shape 179818 2360 0 1 0 2 1 = 5410200491251586570018481 :=
  phase_of_block (n := 267) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 0).shape) (A := 179818) (h := 2360) (r := 0) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,4081322821776082979583225), (128,1321963945879772177866653), (11,6913723595731412568603)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_1_0 : Checked (bank 1 0) 0 0 2 := by
  refine checked_from_values (bank 1 0) 0 0 2
    (P3_7_1.checked (bank 1 0) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1257_266)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_0_2359_0 receipt_1_0_2359_1 receipt_1_0_2360_0 receipt_1_0_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_2_0_2359_0 : fastPhase (bank 2 0).shape 179818 2359 0 1 0 7 0 = 2845272281986082077875128 :=
  phase_of_block (n := 267) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 0).shape) (A := 179818) (h := 2359) (r := 0) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,2156528963108692506472521), (128,684594411722011523098564), (11,4148907155378048304043)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_0_2359_1 : fastPhase (bank 2 0).shape 179818 2359 0 1 0 7 1 = 2821688603013920890913935 :=
  phase_of_block (n := 267) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 0).shape) (A := 179818) (h := 2359) (r := 0) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,2143359771772483794496225), (128,674874386130197821755453), (11,3454445111239274662257)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_0_2360_0 : fastPhase (bank 2 0).shape 179818 2360 0 1 0 7 0 = 2845294447376338889407043 :=
  phase_of_block (n := 267) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 0).shape) (A := 179818) (h := 2360) (r := 0) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,2156547103238348699166276), (128,684598421541304287776250), (11,4148922596685902464517)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_0_2360_1 : fastPhase (bank 2 0).shape 179818 2360 0 1 0 7 1 = 2821710624676792232246766 :=
  phase_of_block (n := 267) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 0).shape) (A := 179818) (h := 2360) (r := 0) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,2143377819336688390570404), (128,674878347322832612203605), (11,3454458017271229472757)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_2_0 : Checked (bank 2 0) 0 0 7 := by
  refine checked_from_values (bank 2 0) 0 0 7
    (P3_7_1.checked (bank 2 0) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1257_266)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_0_2359_0 receipt_2_0_2359_1 receipt_2_0_2360_0 receipt_2_0_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_3_0_2359_0 : fastPhase (bank 3 0).shape 179818 2359 0 1 1 1 0 = 216123068822634589257840 :=
  phase_of_block (n := 193) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 0).shape) (A := 179818) (h := 2359) (r := 0) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,195066296290084298229920), (65,21056772532550291027920)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_0_2359_1 : fastPhase (bank 3 0).shape 179818 2359 0 1 1 1 1 = 213674232777911987552816 :=
  phase_of_block (n := 193) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 0).shape) (A := 179818) (h := 2359) (r := 0) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,193283125021467888320544), (65,20391107756444099232272)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_0_2360_0 : fastPhase (bank 3 0).shape 179818 2360 0 1 1 1 0 = 216124533055570342742152 :=
  phase_of_block (n := 193) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 0).shape) (A := 179818) (h := 2360) (r := 0) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,195067698303841690052768), (65,21056834751728652689384)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_0_2360_1 : fastPhase (bank 3 0).shape 179818 2360 0 1 1 1 1 = 213675681460647340930864 :=
  phase_of_block (n := 193) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 0).shape) (A := 179818) (h := 2360) (r := 0) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,193284513308914401760800), (65,20391168151732939170064)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_3_0 : Checked (bank 3 0) 0 1 1 := by
  refine checked_from_values (bank 3 0) 0 1 1
    (P3_7_1.checked (bank 3 0) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_907_192)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_0_2359_0 receipt_3_0_2359_1 receipt_3_0_2360_0 receipt_3_0_2360_1 (by decide +kernel) (by decide +kernel)

def group0_stage (i : Fin 1) : Fin 17 :=
  ⟨0+i.val, by have := i.isLt; omega⟩

theorem group0_checked (rect : Fin 4) (i : Fin 1) :
    Checked (bank rect (group0_stage i)) (reserve (group0_stage i))
      (excess rect) (seed rect) := by
  fin_cases i
  · fin_cases rect
    · exact receipt_0_0
    · exact receipt_1_0
    · exact receipt_2_0
    · exact receipt_3_0


end Lower6960.RescueSource

end Merged_R6960RescueSourceReceipt0

end Merged_R6960RescueSourceReceipt0

-- merged module R6960RescueSourceReceipt1
section Merged_R6960RescueSourceReceipt1

set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

namespace Lower6960.RescueSource
open P1_7 (Bank debit)
open P1_7_1_3 (blockEstimate block_append momentEstimate)
open HelperSource (WidthGuard)

theorem moment_977_207 : momentEstimate 977 207 = 24758176234 :=
  MiscMom.moment_of_fast 977 207 _ (by decide +kernel)

theorem moment_1047_222 : momentEstimate 1047 222 = 32653699308 :=
  MiscMom.moment_of_fast 1047 222 _ (by decide +kernel)

theorem moment_1117_237 : momentEstimate 1117 237 = 42302192650 :=
  MiscMom.moment_of_fast 1117 237 _ (by decide +kernel)

theorem moment_1326_281 : momentEstimate 1326 281 = 83828003187 :=
  MiscMom.moment_of_fast 1326 281 _ (by decide +kernel)

theorem moment_1327_281 : momentEstimate 1327 281 = 84031339757 :=
  MiscMom.moment_of_fast 1327 281 _ (by decide +kernel)

theorem moment_1341_282 : momentEstimate 1341 282 = 87154749585 :=
  MiscMom.moment_of_fast 1341 282 _ (by decide +kernel)

theorem moment_1387_302 : momentEstimate 1387 302 = 102461756220 :=
  MiscMom.moment_of_fast 1387 302 _ (by decide +kernel)

theorem moment_1392_291 : momentEstimate 1392 291 = 100699468110 :=
  MiscMom.moment_of_fast 1392 291 _ (by decide +kernel)

private theorem receipt_0_1_2359_0 : fastPhase (bank 0 1).shape 179818 2359 1 1 0 1 0 = 9630041052607449243566952 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 1).shape) (A := 179818) (h := 2359) (r := 1) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,6989556470554152313187762), (128,2569453358232007299224508), (26,71031223821289631154682)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_1_2359_1 : fastPhase (bank 0 1).shape 179818 2359 1 1 0 1 1 = 9556188074924366487844704 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 1).shape) (A := 179818) (h := 2359) (r := 1) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,6951392110925555682999894), (128,2539068053159057657481840), (26,65727910839753147362970)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_1_2360_0 : fastPhase (bank 0 1).shape 179818 2360 1 1 0 1 0 = 9630115593855094601061475 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 1).shape) (A := 179818) (h := 2360) (r := 1) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,6989615393361176373693772), (128,2569468697750383108115600), (26,71031502743535119252103)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_1_2360_1 : fastPhase (bank 0 1).shape 179818 2360 1 1 0 1 1 = 9556262174263828951027799 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 1).shape) (A := 179818) (h := 2360) (r := 1) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,6951450767402923269798494), (128,2539083237026679457810724), (26,65728169834226223418581)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_0_1 : Checked (bank 0 1) 1 0 1 := by
  refine checked_from_values (bank 0 1) 1 0 1
    (P3_7_1.checked (bank 0 1) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1327_281)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_1_2359_0 receipt_0_1_2359_1 receipt_0_1_2360_0 receipt_0_1_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_1_1_2359_0 : fastPhase (bank 1 1).shape 179818 2359 1 1 0 2 0 = 8634562712494634148136069 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 1).shape) (A := 179818) (h := 2359) (r := 1) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,6273149874890332774876773), (128,2298050520603025514484402), (26,63362317001275858774894)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_1_2359_1 : fastPhase (bank 1 1).shape 179818 2359 1 1 0 2 1 = 8568169612977548360271997 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 1).shape) (A := 179818) (h := 2359) (r := 1) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,6238720230268266661564996), (128,2270818961800344647620431), (26,58630420908937051086570)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_1_2360_0 : fastPhase (bank 1 1).shape 179818 2360 1 1 0 2 0 = 8634629570336281279258705 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 1).shape) (A := 179818) (h := 2360) (r := 1) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,6273202762990029977365852), (128,2298064241534916172134870), (26,63362565811335129757983)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_1_2360_1 : fastPhase (bank 1 1).shape 179818 2360 1 1 0 2 1 = 8568236072917162742300922 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 1).shape) (A := 179818) (h := 2360) (r := 1) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,6238772877817258354497015), (128,2270832543161982016441378), (26,58630651937922371362529)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_1_1 : Checked (bank 1 1) 1 0 2 := by
  refine checked_from_values (bank 1 1) 1 0 2
    (P3_7_1.checked (bank 1 1) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1327_281)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_1_2359_0 receipt_1_1_2359_1 receipt_1_1_2360_0 receipt_1_1_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_2_1_2359_0 : fastPhase (bank 2 1).shape 179818 2359 1 1 0 7 0 = 4503863838941338244778664 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 1).shape) (A := 179818) (h := 2359) (r := 1) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,3295365720445289968729833), (128,1176679356610874884915077), (26,31818761885173391133754)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_1_2359_1 : fastPhase (bank 2 1).shape 179818 2359 1 1 0 7 1 = 4468566237615262605586582 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 1).shape) (A := 179818) (h := 2359) (r := 1) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,3276602951785875525195781), (128,1162525085081616677356446), (26,29438200747770403034355)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_1_2360_0 : fastPhase (bank 2 1).shape 179818 2360 1 1 0 7 0 = 4503898796496702043112980 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 1).shape) (A := 179818) (h := 2360) (r := 1) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,3295393521141176667007117), (128,1176686388518480657468175), (26,31818886837044718637688)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_1_2360_1 : fastPhase (bank 2 1).shape 179818 2360 1 1 0 7 1 = 4468600981224495458999817 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 1).shape) (A := 179818) (h := 2360) (r := 1) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,3276630620310554930884440), (128,1162532044161480271343428), (26,29438316752460256771949)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_2_1 : Checked (bank 2 1) 1 0 7 := by
  refine checked_from_values (bank 2 1) 1 0 7
    (P3_7_1.checked (bank 2 1) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1327_281)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_1_2359_0 receipt_2_1_2359_1 receipt_2_1_2360_0 receipt_2_1_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_3_1_2359_0 : fastPhase (bank 3 1).shape 179818 2359 1 1 1 1 0 = 353655276104630608184076 :=
  phase_of_block (n := 208) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 1).shape) (A := 179818) (h := 2359) (r := 1) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,308235561449937969831648), (80,45419714654692638352428)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_1_2359_1 : fastPhase (bank 3 1).shape 179818 2359 1 1 1 1 1 = 349935777080447830839996 :=
  phase_of_block (n := 208) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 1).shape) (A := 179818) (h := 2359) (r := 1) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,305691935680484873975904), (80,44243841399962956864092)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_1_2360_0 : fastPhase (bank 3 1).shape 179818 2360 1 1 1 1 0 = 353657661009444585093300 :=
  phase_of_block (n := 208) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 1).shape) (A := 179818) (h := 2360) (r := 1) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,308237801832621057127200), (80,45419859176823527966100)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_1_2360_1 : fastPhase (bank 3 1).shape 179818 2360 1 1 1 1 1 = 349938138490303142086164 :=
  phase_of_block (n := 208) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 1).shape) (A := 179818) (h := 2360) (r := 1) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,305694156027453311414304), (80,44243982462849830671860)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_3_1 : Checked (bank 3 1) 1 1 1 := by
  refine checked_from_values (bank 3 1) 1 1 1
    (P3_7_1.checked (bank 3 1) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_977_207)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_1_2359_0 receipt_3_1_2359_1 receipt_3_1_2360_0 receipt_3_1_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_0_2_2359_0 : fastPhase (bank 0 2).shape 179818 2359 2 1 0 1 0 = 13735995035288070815613627 :=
  phase_of_block (n := 283) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 2).shape) (A := 179818) (h := 2359) (r := 2) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,9940485494045992698716960), (128,3686750391603879716358841),
      (27,108759149638198400537826)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_2_2359_1 : fastPhase (bank 0 2).shape 179818 2359 2 1 0 1 1 = 13631174883727371983503788 :=
  phase_of_block (n := 283) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 2).shape) (A := 179818) (h := 2359) (r := 2) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,9886599975618448504911840), (128,3643646926273448063304909),
      (27,100927981835475415287039)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_2_2360_0 : fastPhase (bank 0 2).shape 179818 2360 2 1 0 1 0 = 13736100343552555515413778 :=
  phase_of_block (n := 283) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 2).shape) (A := 179818) (h := 2360) (r := 2) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,9940568359606589947290720), (128,3686772402412006693291662),
      (27,108759581533958874831396)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_2_2360_1 : fastPhase (bank 0 2).shape 179818 2360 2 1 0 1 1 = 13631279568092119076642662 :=
  phase_of_block (n := 283) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 2).shape) (A := 179818) (h := 2360) (r := 2) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,9886682468488037008368480), (128,3643668715614093731360721),
      (27,100928383989988336913461)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_0_2 : Checked (bank 0 2) 2 0 1 := by
  refine checked_from_values (bank 0 2) 2 0 1
    (P3_7_1.checked (bank 0 2) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1341_282)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_2_2359_0 receipt_0_2_2359_1 receipt_0_2_2360_0 receipt_0_2_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_1_2_2359_0 : fastPhase (bank 1 2).shape 179818 2359 2 1 0 2 0 = 12333723414899549515762197 :=
  phase_of_block (n := 283) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 2).shape) (A := 179818) (h := 2359) (r := 2) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,8933205445991058848594400), (128,3303288777072867313637731), (27,97229191835623353530066)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_2_2359_1 : fastPhase (bank 1 2).shape 179818 2359 2 1 0 2 1 = 12239391385803929730885286 :=
  phase_of_block (n := 283) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 2).shape) (A := 179818) (h := 2359) (r := 2) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,8884564830069180295307104), (128,3264599839682703193085127), (27,90226716052046242493055)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_2_2360_0 : fastPhase (bank 1 2).shape 179818 2360 2 1 0 2 0 = 12333817998620620531254778 :=
  phase_of_block (n := 283) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 2).shape) (A := 179818) (h := 2360) (r := 2) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,8933279920146598458304800), (128,3303308500527085206210642), (27,97229577946936866739336)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_2_2360_1 : fastPhase (bank 1 2).shape 179818 2360 2 1 0 2 1 = 12239485407303003016325277 :=
  phase_of_block (n := 283) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 2).shape) (A := 179818) (h := 2360) (r := 2) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,8884638967472443593066720), (128,3264619364261856969339978), (27,90227075568702453918579)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_1_2 : Checked (bank 1 2) 2 0 2 := by
  refine checked_from_values (bank 1 2) 2 0 2
    (P3_7_1.checked (bank 1 2) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1341_282)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_2_2359_0 receipt_1_2_2359_1 receipt_1_2_2360_0 receipt_1_2_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_2_2_2359_0 : fastPhase (bank 2 2).shape 179818 2359 2 1 0 7 0 = 6492821146593186459260925 :=
  phase_of_block (n := 283) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 2).shape) (A := 179818) (h := 2359) (r := 2) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,4731370394192367036278304), (128,1711887346130013048172219), (27,49563406270806374810402)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_2_2359_1 : fastPhase (bank 2 2).shape 179818 2359 2 1 0 7 1 = 6442346711393495526558154 :=
  phase_of_block (n := 283) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 2).shape) (A := 179818) (h := 2359) (r := 2) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,4704782399618221053563488), (128,1691576208554396431753101), (27,45988103220878041241565)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_2_2360_0 : fastPhase (bank 2 2).shape 179818 2360 2 1 0 7 0 = 6492871037755978604946040 :=
  phase_of_block (n := 283) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 2).shape) (A := 179818) (h := 2360) (r := 2) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,4731409859476842104467104), (128,1711897575175709321443338), (27,49563603103427179035598)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_2_2360_1 : fastPhase (bank 2 2).shape 179818 2360 2 1 0 7 1 = 6442396298863998305923746 :=
  phase_of_block (n := 283) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 2).shape) (A := 179818) (h := 2360) (r := 2) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,4704821679538491044789280), (128,1691586332852969076824997), (27,45988286472538184309469)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_2_2 : Checked (bank 2 2) 2 0 7 := by
  refine checked_from_values (bank 2 2) 2 0 7
    (P3_7_1.checked (bank 2 2) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1341_282)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_2_2359_0 receipt_2_2_2359_1 receipt_2_2_2360_0 receipt_2_2_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_3_2_2359_0 : fastPhase (bank 3 2).shape 179818 2359 2 1 1 1 0 = 558368513191187748771512 :=
  phase_of_block (n := 223) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 2).shape) (A := 179818) (h := 2359) (r := 2) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,469547617856445800596512), (95,88820895334741948175000)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_2_2359_1 : fastPhase (bank 3 2).shape 179818 2359 2 1 1 1 1 = 552889345626826915416241 :=
  phase_of_block (n := 223) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 2).shape) (A := 179818) (h := 2359) (r := 2) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,466016763621493559639200), (95,86872582005333355777041)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_2_2360_0 : fastPhase (bank 3 2).shape 179818 2360 2 1 1 1 0 = 558372263384573831488120 :=
  phase_of_block (n := 223) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 2).shape) (A := 179818) (h := 2360) (r := 2) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,469551067788544996513056), (95,88821195596028834975064)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_2_2360_1 : fastPhase (bank 3 2).shape 179818 2360 2 1 1 1 1 = 552893061368425065209054 :=
  phase_of_block (n := 223) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 2).shape) (A := 179818) (h := 2360) (r := 2) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,466020185180048051541280), (95,86872876188377013667774)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_3_2 : Checked (bank 3 2) 2 1 1 := by
  refine checked_from_values (bank 3 2) 2 1 1
    (P3_7_1.checked (bank 3 2) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1047_222)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_2_2359_0 receipt_3_2_2359_1 receipt_3_2_2360_0 receipt_3_2_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_0_3_2359_0 : fastPhase (bank 0 3).shape 179818 2359 3 1 0 1 0 = 20590630853382715040133328 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 3).shape) (A := 179818) (h := 2359) (r := 3) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,14940717151171454928642004), (128,5497817419396684296881982),
      (26,152096282814575814609342)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_3_2359_1 : fastPhase (bank 0 3).shape 179818 2359 3 1 0 1 1 = 20432838317806511310329168 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 3).shape) (A := 179818) (h := 2359) (r := 3) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,14859256973095353653084696), (128,5432840050510719708464142),
      (26,140741294200437948780330)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_3_2360_0 : fastPhase (bank 0 3).shape 179818 2360 3 1 0 1 0 = 20590789089745404932984231 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 3).shape) (A := 179818) (h := 2360) (r := 3) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,14940842291962092423972752), (128,5497849926737097161750638),
      (26,152096871046215347260841)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_3_2360_1 : fastPhase (bank 0 3).shape 179818 2360 3 1 0 1 1 = 20432995618731633800543708 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 3).shape) (A := 179818) (h := 2360) (r := 3) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,14859381549652646478755660), (128,5432872228638161682560637),
      (26,140741840440825639227411)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_0_3 : Checked (bank 0 3) 3 0 1 := by
  refine checked_from_values (bank 0 3) 3 0 1
    (P3_7_1.checked (bank 0 3) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1326_281)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_3_2359_0 receipt_0_3_2359_1 receipt_0_3_2360_0 receipt_0_3_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_1_3_2359_0 : fastPhase (bank 1 3).shape 179818 2359 3 1 0 2 0 = 18470410449504050877866293 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 3).shape) (A := 179818) (h := 2359) (r := 3) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,13411219630965347011863043), (128,4923233420331083604867183),
      (26,135957398207620261136067)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_3_2359_1 : fastPhase (bank 1 3).shape 179818 2359 3 1 0 2 1 = 18328610802752786976668082 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 3).shape) (A := 179818) (h := 2359) (r := 3) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,13337839842034019138679906), (128,4864965370004846706232881),
      (26,125805590713921131755295)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_3_2360_0 : fastPhase (bank 1 3).shape 179818 2360 3 1 0 2 0 = 18470552424577799536550643 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 3).shape) (A := 179818) (h := 2360) (r := 3) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,13411331967810385400626725), (128,4923262532742658029290649),
      (26,135957924024756106633269)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_3_2360_1 : fastPhase (bank 1 3).shape 179818 2360 3 1 0 2 1 = 18328751936276248949849622 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 3).shape) (A := 179818) (h := 2360) (r := 3) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,13337951670200290222039968), (128,4864994187087415839336975),
      (26,125806078988542888472679)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_1_3 : Checked (bank 1 3) 3 0 2 := by
  refine checked_from_values (bank 1 3) 3 0 2
    (P3_7_1.checked (bank 1 3) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1326_281)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_3_2359_0 receipt_1_3_2359_1 receipt_1_3_2360_0 receipt_1_3_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_2_3_2359_0 : fastPhase (bank 2 3).shape 179818 2359 3 1 0 7 0 = 9644442856132997806753779 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 3).shape) (A := 179818) (h := 2359) (r := 3) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,7036797562219460142489219), (128,2538463226756481026406318), (26,69182067157056637858242)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_3_2359_1 : fastPhase (bank 2 3).shape 179818 2359 3 1 0 7 1 = 9569427338429385644526193 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 3).shape) (A := 179818) (h := 2359) (r := 3) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,6997306986666192574638061), (128,2508110425734950074222822), (26,64009926028242995665310)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_3_2360_0 : fastPhase (bank 2 3).shape 179818 2360 3 1 0 7 0 = 9644517112362138248557776 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 3).shape) (A := 179818) (h := 2360) (r := 3) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,7036856530953689350304924), (128,2538478246679152071894503), (26,69182334729296826358349)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_3_2360_1 : fastPhase (bank 2 3).shape 179818 2360 3 1 0 7 1 = 9569501145939597610980143 :=
  phase_of_block (n := 282) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 3).shape) (A := 179818) (h := 2360) (r := 3) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,6997365680067591637400174), (128,2508125291401237805989080), (26,64010174470768167590889)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_2_3 : Checked (bank 2 3) 3 0 7 := by
  refine checked_from_values (bank 2 3) 3 0 7
    (P3_7_1.checked (bank 2 3) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1326_281)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_3_2359_0 receipt_2_3_2359_1 receipt_2_3_2360_0 receipt_2_3_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_3_3_2359_0 : fastPhase (bank 3 3).shape 179818 2359 3 1 1 1 0 = 854638317776162520604290 :=
  phase_of_block (n := 238) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 3).shape) (A := 179818) (h := 2359) (r := 3) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,693256944092452864938144), (110,161381373683709655666146)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_3_2359_1 : fastPhase (bank 3 3).shape 179818 2359 3 1 1 1 1 = 846778400647457918642849 :=
  phase_of_block (n := 238) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 3).shape) (A := 179818) (h := 2359) (r := 3) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,688469362908471684705440), (110,158309037738986233937409)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_3_2360_0 : fastPhase (bank 3 3).shape 179818 2360 3 1 1 1 0 = 854644037429466495970024 :=
  phase_of_block (n := 238) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 3).shape) (A := 179818) (h := 2360) (r := 3) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,693262089929402240069088), (110,161381947500064255900936)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_3_2360_1 : fastPhase (bank 3 3).shape 179818 2360 3 1 1 1 1 = 846784071078435523458131 :=
  phase_of_block (n := 238) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 3).shape) (A := 179818) (h := 2360) (r := 3) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,688474469592966809314400), (110,158309601485468714143731)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_3_3 : Checked (bank 3 3) 3 1 1 := by
  refine checked_from_values (bank 3 3) 3 1 1
    (P3_7_1.checked (bank 3 3) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1117_237)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_3_2359_0 receipt_3_3_2359_1 receipt_3_3_2360_0 receipt_3_3_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_0_4_2359_0 : fastPhase (bank 0 4).shape 179818 2359 4 1 0 1 0 = 31848728948298841697130334 :=
  phase_of_block (n := 292) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 4).shape) (A := 179818) (h := 2359) (r := 4) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,22565421200238256272617173), (128,8863021353129825510321267),
      (36,420286394930759914191894)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_4_2359_1 : fastPhase (bank 0 4).shape 179818 2359 4 1 0 1 1 = 31613334413113404125792443 :=
  phase_of_block (n := 292) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 4).shape) (A := 179818) (h := 2359) (r := 4) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,22447890277258017435753375), (128,8768112400620694197003638),
      (36,397331735234692493035430)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_4_2360_0 : fastPhase (bank 0 4).shape 179818 2360 4 1 0 1 0 = 31848972916253239267001857 :=
  phase_of_block (n := 292) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 4).shape) (A := 179818) (h := 2360) (r := 4) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,22565610110918244587888050), (128,8863074707442011546840869),
      (36,420288097892983132272938)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_4_2360_1 : fastPhase (bank 0 4).shape 179818 2360 4 1 0 1 1 = 31613576984696677805138544 :=
  phase_of_block (n := 292) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 4).shape) (A := 179818) (h := 2360) (r := 4) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,22448078372069395707711201), (128,8768165262285059233001445),
      (36,397333350342222864425898)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_0_4 : Checked (bank 0 4) 4 0 1 := by
  refine checked_from_values (bank 0 4) 4 0 1
    (P3_7_1.checked (bank 0 4) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1392_291)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_4_2359_0 receipt_0_4_2359_1 receipt_0_4_2360_0 receipt_0_4_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_1_4_2359_0 : fastPhase (bank 1 4).shape 179818 2359 4 1 0 2 0 = 28661441097410756309334940 :=
  phase_of_block (n := 292) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 4).shape) (A := 179818) (h := 2359) (r := 4) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,20320057162515937008827685), (128,7964315043826819215542671),
      (36,377068891068000084964584)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_4_2359_1 : fastPhase (bank 1 4).shape 179818 2359 4 1 0 2 1 = 28449258175417851689705271 :=
  phase_of_block (n := 292) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 4).shape) (A := 179818) (h := 2359) (r := 4) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,20213877503287247192287695), (128,7878910237951993428407078),
      (36,356470434178611069010498)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_4_2360_0 : fastPhase (bank 1 4).shape 179818 2360 4 1 0 2 0 = 28661660694653315649203877 :=
  phase_of_block (n := 292) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 4).shape) (A := 179818) (h := 2360) (r := 4) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,20320227284285611769883756), (128,7964362991439742258405591),
      (36,377070418927961620914530)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_4_2360_1 : fastPhase (bank 1 4).shape 179818 2360 4 1 0 2 1 = 28449476512751359066630665 :=
  phase_of_block (n := 292) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 4).shape) (A := 179818) (h := 2360) (r := 4) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,20214046887447694181479011), (128,7878957742104033372411584),
      (36,356471883199631512740070)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_1_4 : Checked (bank 1 4) 4 0 2 := by
  refine checked_from_values (bank 1 4) 4 0 2
    (P3_7_1.checked (bank 1 4) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1392_291)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_4_2359_0 receipt_1_4_2359_1 receipt_1_4_2360_0 receipt_1_4_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_2_4_2359_0 : fastPhase (bank 2 4).shape 179818 2359 4 1 0 7 0 = 15307605996981316071440128 :=
  phase_of_block (n := 292) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 4).shape) (A := 179818) (h := 2359) (r := 4) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,10902134642734390192312161), (128,4208515286625877493666197),
      (36,196956067621048385461770)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_4_2359_1 : fastPhase (bank 2 4).shape 179818 2359 4 1 0 7 1 = 15192949699025063764064874 :=
  phase_of_block (n := 292) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 4).shape) (A := 179818) (h := 2359) (r := 4) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,10843841659343934771037815), (128,4162927254397855985872565),
      (36,186180785283273007154494)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_4_2360_0 : fastPhase (bank 2 4).shape 179818 2360 4 1 0 7 0 = 15307723451619651547049220 :=
  phase_of_block (n := 292) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 4).shape) (A := 179818) (h := 2360) (r := 4) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,10902225949691677847154648), (128,4208540636210614839753661),
      (36,196956865717358860140911)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_4_2360_1 : fastPhase (bank 2 4).shape 179818 2360 4 1 0 7 1 = 15193066468116701094587823 :=
  phase_of_block (n := 292) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 4).shape) (A := 179818) (h := 2360) (r := 4) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,10843932559280213801643615), (128,4162952366706731367212957),
      (36,186181542129755925731251)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_2_4 : Checked (bank 2 4) 4 0 7 := by
  refine checked_from_values (bank 2 4) 4 0 7
    (P3_7_1.checked (bank 2 4) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1392_291)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_4_2359_0 receipt_2_4_2359_1 receipt_2_4_2360_0 receipt_2_4_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_3_4_2359_0 : fastPhase (bank 3 4).shape 179818 2359 4 1 1 1 0 = 2300624992170228171286144 :=
  phase_of_block (n := 303) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 4).shape) (A := 179818) (h := 2359) (r := 4) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,1606812472231854683252224), (128,648821466586642278778368), (47,44991053351731209255552)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_4_2359_1 : fastPhase (bank 3 4).shape 179818 2359 4 1 1 1 1 = 2283915246710472648482076 :=
  phase_of_block (n := 303) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 4).shape) (A := 179818) (h := 2359) (r := 4) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,1598548139179997170745216), (128,642293128139180915908480), (47,43073979391294561828380)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_4_2360_0 : fastPhase (bank 3 4).shape 179818 2360 4 1 1 1 0 = 2300640171507159228692460 :=
  phase_of_block (n := 303) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 4).shape) (A := 179818) (h := 2360) (r := 4) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,1606824829549627218324000), (128,648824211343548582582816), (47,44991130613983427785644)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_4_2360_1 : fastPhase (bank 3 4).shape 179818 2360 4 1 1 1 1 = 2283930323062566775184140 :=
  phase_of_block (n := 303) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 4).shape) (A := 179818) (h := 2360) (r := 4) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,1598560425070048209435680), (128,642295844414875562978336), (47,43074053577643002770124)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_3_4 : Checked (bank 3 4) 4 1 1 := by
  refine checked_from_values (bank 3 4) 4 1 1
    (P3_7_1.checked (bank 3 4) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1387_302)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_4_2359_0 receipt_3_4_2359_1 receipt_3_4_2360_0 receipt_3_4_2360_1 (by decide +kernel) (by decide +kernel)

def group1_stage (i : Fin 4) : Fin 17 :=
  ⟨1+i.val, by have := i.isLt; omega⟩

theorem group1_checked (rect : Fin 4) (i : Fin 4) :
    Checked (bank rect (group1_stage i)) (reserve (group1_stage i))
      (excess rect) (seed rect) := by
  fin_cases i
  · fin_cases rect
    · exact receipt_0_1
    · exact receipt_1_1
    · exact receipt_2_1
    · exact receipt_3_1
  · fin_cases rect
    · exact receipt_0_2
    · exact receipt_1_2
    · exact receipt_2_2
    · exact receipt_3_2
  · fin_cases rect
    · exact receipt_0_3
    · exact receipt_1_3
    · exact receipt_2_3
    · exact receipt_3_3
  · fin_cases rect
    · exact receipt_0_4
    · exact receipt_1_4
    · exact receipt_2_4
    · exact receipt_3_4


end Lower6960.RescueSource

end Merged_R6960RescueSourceReceipt1

end Merged_R6960RescueSourceReceipt1

-- merged module R6960RescueSourceReceipt2
section Merged_R6960RescueSourceReceipt2

set_option Elab.async true
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

namespace Lower6960.RescueSource
open P1_7 (Bank debit)
open P1_7_1_3 (blockEstimate block_append momentEstimate)
open HelperSource (WidthGuard)

theorem moment_1696_356 : momentEstimate 1696 356 = 222371564601 :=
  MiscMom.moment_of_fast 1696 356 _ (by decide +kernel)

theorem moment_1696_370 : momentEstimate 1696 370 = 229159736517 :=
  MiscMom.moment_of_fast 1696 370 _ (by decide +kernel)

theorem moment_1809_380 : momentEstimate 1809 380 = 287901786632 :=
  MiscMom.moment_of_fast 1809 380 _ (by decide +kernel)

theorem moment_1809_395 : momentEstimate 1809 395 = 296724029248 :=
  MiscMom.moment_of_fast 1809 395 _ (by decide +kernel)

theorem moment_1817_380 : momentEstimate 1817 380 = 292013331876 :=
  MiscMom.moment_of_fast 1817 380 _ (by decide +kernel)

theorem moment_2285_480 : momentEstimate 2285 480 = 732176567216 :=
  MiscMom.moment_of_fast 2285 480 _ (by decide +kernel)

theorem moment_2285_498 : momentEstimate 2285 498 = 753510622290 :=
  MiscMom.moment_of_fast 2285 498 _ (by decide +kernel)

private theorem receipt_0_5_2359_0 : fastPhase (bank 0 5).shape 179818 2359 5 1 0 1 0 = 52209815748559027184910222 :=
  phase_of_block (n := 357) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 5).shape) (A := 179818) (h := 2359) (r := 5) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,32090974217140337048559616), (128,16444188410928575317060663),
      (101,3674653120490114819289943)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_5_2359_1 : fastPhase (bank 0 5).shape 179818 2359 5 1 0 1 1 = 51893771075761025830532589 :=
  phase_of_block (n := 357) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 5).shape) (A := 179818) (h := 2359) (r := 5) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,31959412462546846365865344), (128,16333510924268776573255875),
      (101,3600847688945402891411370)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_5_2360_0 : fastPhase (bank 0 5).shape 179818 2360 5 1 0 1 0 = 52210213658627101234930350 :=
  phase_of_block (n := 357) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 5).shape) (A := 179818) (h := 2360) (r := 5) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,32091246487400997903568960), (128,16444296591815446334974448),
      (101,3674670579410656996386942)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_5_2360_1 : fastPhase (bank 0 5).shape 179818 2360 5 1 0 1 1 = 51894167118197107402644213 :=
  phase_of_block (n := 357) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 5).shape) (A := 179818) (h := 2360) (r := 5) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,31959683807434762056946880), (128,16333618475413542895298770),
      (101,3600864835348802450398563)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_0_5 : Checked (bank 0 5) 5 0 1 := by
  refine checked_from_values (bank 0 5) 5 0 1
    (P3_7_1.checked (bank 0 5) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1696_356)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_5_2359_0 receipt_0_5_2359_1 receipt_0_5_2360_0 receipt_0_5_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_1_5_2359_0 : fastPhase (bank 1 5).shape 179818 2359 5 1 0 2 0 = 46902468021115317962559336 :=
  phase_of_block (n := 357) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 5).shape) (A := 179818) (h := 2359) (r := 5) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,28861436947913444218583488), (128,14751765671627144305622983),
      (101,3289265401574729438352865)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_5_2359_1 : fastPhase (bank 1 5).shape 179818 2359 5 1 0 2 1 = 46617888469656701498472741 :=
  phase_of_block (n := 357) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 5).shape) (A := 179818) (h := 2359) (r := 5) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,28742538543763505459069184), (128,14652194130046026255274881),
      (101,3223155795847169784128676)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_5_2360_0 : fastPhase (bank 1 5).shape 179818 2360 5 1 0 2 0 = 46902825584266991849725077 :=
  phase_of_block (n := 357) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 5).shape) (A := 179818) (h := 2360) (r := 5) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,28861681829159471843282944), (128,14751862724961680602094954),
      (101,3289281030145839404347179)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_5_2360_1 : fastPhase (bank 1 5).shape 179818 2360 5 1 0 2 1 = 46618244348789406443472624 :=
  phase_of_block (n := 357) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 5).shape) (A := 179818) (h := 2360) (r := 5) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,28742782587822503531127680), (128,14652290616529863122750911),
      (101,3223171144437039789594033)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_1_5 : Checked (bank 1 5) 5 0 2 := by
  refine checked_from_values (bank 1 5) 5 0 2
    (P3_7_1.checked (bank 1 5) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1696_356)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_5_2359_0 receipt_1_5_2359_1 receipt_1_5_2360_0 receipt_1_5_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_2_5_2359_0 : fastPhase (bank 2 5).shape 179818 2359 5 1 0 7 0 = 24782189218028098801387691 :=
  phase_of_block (n := 357) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 5).shape) (A := 179818) (h := 2359) (r := 5) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,15374571540781802447333568), (128,7714755793333521272996496),
      (101,1692861883912775081057627)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_5_2359_1 : fastPhase (bank 2 5).shape 179818 2359 5 1 0 7 1 = 24629281253259065553261147 :=
  phase_of_block (n := 357) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 5).shape) (A := 179818) (h := 2359) (r := 5) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,15309016971635925313804672), (128,7661595948710983655366890),
      (101,1658668332912156584089585)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_5_2360_0 : fastPhase (bank 2 5).shape 179818 2360 5 1 0 7 0 = 24782378537300313380025718 :=
  phase_of_block (n := 357) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 5).shape) (A := 179818) (h := 2360) (r := 5) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,15374702033669311636576800), (128,7714806573645479281186607),
      (101,1692869929985522462262311)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_5_2360_1 : fastPhase (bank 2 5).shape 179818 2360 5 1 0 7 1 = 24629469658775263458482610 :=
  phase_of_block (n := 357) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 5).shape) (A := 179818) (h := 2360) (r := 5) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,15309146999550437747179680), (128,7661646425245799792641497),
      (101,1658676233979025918661433)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_2_5 : Checked (bank 2 5) 5 0 7 := by
  refine checked_from_values (bank 2 5) 5 0 7
    (P3_7_1.checked (bank 2 5) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1696_356)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_5_2359_0 receipt_2_5_2359_1 receipt_2_5_2360_0 receipt_2_5_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_3_5_2359_0 : fastPhase (bank 3 5).shape 179818 2359 5 1 1 1 0 = 6235887735099074744019349 :=
  phase_of_block (n := 371) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 5).shape) (A := 179818) (h := 2359) (r := 5) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,3772041337147178468052448), (128,1960040005477657700589024),
      (115,503806392474238575377877)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_5_2359_1 : fastPhase (bank 3 5).shape 179818 2359 5 1 1 1 1 = 6198842374770738444931137 :=
  phase_of_block (n := 371) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 5).shape) (A := 179818) (h := 2359) (r := 5) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,3756785034142476698368800), (128,1947311365606146921638688),
      (115,494745975022114824923649)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_5_2360_0 : fastPhase (bank 3 5).shape 179818 2360 5 1 1 1 0 = 6235928883803974331340693 :=
  phase_of_block (n := 371) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 5).shape) (A := 179818) (h := 2360) (r := 5) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,3772071364902596559931104), (128,1960049842191485491451616),
      (115,503807676709892279957973)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_5_2360_1 : fastPhase (bank 3 5).shape 179818 2360 5 1 1 1 1 = 6198883295124127398952014 :=
  phase_of_block (n := 371) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 5).shape) (A := 179818) (h := 2360) (r := 5) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,3756814924086543244447584), (128,1947321132987303367769952),
      (115,494747238050280786734478)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_3_5 : Checked (bank 3 5) 5 1 1 := by
  refine checked_from_values (bank 3 5) 5 1 1
    (P3_7_1.checked (bank 3 5) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1696_370)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_5_2359_0 receipt_3_5_2359_1 receipt_3_5_2360_0 receipt_3_5_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_0_6_2359_0 : fastPhase (bank 0 6).shape 179818 2359 7 1 0 1 0 = 100424248562057944154159344 :=
  phase_of_block (n := 381) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 6).shape) (A := 179818) (h := 2359) (r := 7) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,58778265899368218944800036), (128,32070585476402042965846152),
      (125,9575397186287682243513156)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_6_2359_1 : fastPhase (bank 0 6).shape 179818 2359 7 1 0 1 1 = 99854675329364859233124210 :=
  phase_of_block (n := 381) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 6).shape) (A := 179818) (h := 2359) (r := 7) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,58555046318472817367735556), (128,31880497311077722960511358),
      (125,9419131699814318904877296)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_6_2360_0 : fastPhase (bank 0 6).shape 179818 2360 7 1 0 1 0 = 100425014695149435211699218 :=
  phase_of_block (n := 381) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 6).shape) (A := 179818) (h := 2360) (r := 7) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,58778769138807546556912188), (128,32070801342606573208886589),
      (125,9575444213735315445900441)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_6_2360_1 : fastPhase (bank 0 6).shape 179818 2360 7 1 0 1 1 = 99855438102047382108813777 :=
  phase_of_block (n := 381) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 6).shape) (A := 179818) (h := 2360) (r := 7) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,58555547975204332776120651), (128,31880712073603128526025685),
      (125,9419178053239920806667441)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_0_6 : Checked (bank 0 6) 7 0 1 := by
  refine checked_from_values (bank 0 6) 7 0 1
    (P3_7_1.checked (bank 0 6) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1817_380)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_6_2359_0 receipt_0_6_2359_1 receipt_0_6_2360_0 receipt_0_6_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_1_6_2359_0 : fastPhase (bank 1 6).shape 179818 2359 7 1 0 2 0 = 90350562948123584274548521 :=
  phase_of_block (n := 381) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 6).shape) (A := 179818) (h := 2359) (r := 7) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,52937648879691676095706978), (128,28823398774324243421282217),
      (125,8589515294107664757559326)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_6_2359_1 : fastPhase (bank 1 6).shape 179818 2359 7 1 0 2 1 = 89837078194980147626399553 :=
  phase_of_block (n := 381) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 6).shape) (A := 179818) (h := 2359) (r := 7) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,52735740363500658437312661), (128,28652095102469098302510654),
      (125,8449242729010390886576238)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_6_2360_0 : fastPhase (bank 1 6).shape 179818 2360 7 1 0 2 0 = 90351252405529263749913201 :=
  phase_of_block (n := 381) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 6).shape) (A := 179818) (h := 2360) (r := 7) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,52938102130268715999366561), (128,28823592793533402334666191),
      (125,8589557481727145415880449)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_6_2360_1 : fastPhase (bank 1 6).shape 179818 2360 7 1 0 2 1 = 89837764619168497832916036 :=
  phase_of_block (n := 381) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 6).shape) (A := 179818) (h := 2360) (r := 7) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,52736192181128648261990610), (128,28652288126575244996795349),
      (125,8449284311464604574130077)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_1_6 : Checked (bank 1 6) 7 0 2 := by
  refine checked_from_values (bank 1 6) 7 0 2
    (P3_7_1.checked (bank 1 6) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1817_380)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_6_2359_0 receipt_1_6_2359_1 receipt_1_6_2360_0 receipt_1_6_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_2_6_2359_0 : fastPhase (bank 2 6).shape 179818 2359 7 1 0 7 0 = 48498445748702196839828992 :=
  phase_of_block (n := 381) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 6).shape) (A := 179818) (h := 2359) (r := 7) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,28629467793418586293707200), (128,15355578352539634826314176),
      (125,4513399602743975719807616)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_6_2359_1 : fastPhase (bank 2 6).shape 179818 2359 7 1 0 7 1 = 48218773320373076228729116 :=
  phase_of_block (n := 381) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 6).shape) (A := 179818) (h := 2359) (r := 7) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,28516908022037931471004608), (128,15262540231022923888272320),
      (125,4439325067312220869452188)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_6_2360_0 : fastPhase (bank 2 6).shape 179818 2360 7 1 0 7 0 = 48498814129078782478778998 :=
  phase_of_block (n := 381) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 6).shape) (A := 179818) (h := 2360) (r := 7) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,28629710962350403279627712), (128,15355681388240244373382592),
      (125,4513421778488134825768694)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_6_2360_1 : fastPhase (bank 2 6).shape 179818 2360 7 1 0 7 1 = 48219140042615685524133331 :=
  phase_of_block (n := 381) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 6).shape) (A := 179818) (h := 2360) (r := 7) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,28517150393462786507271424), (128,15262642726149990682512640),
      (125,4439346923002908334349267)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_2_6 : Checked (bank 2 6) 7 0 7 := by
  refine checked_from_values (bank 2 6) 7 0 7
    (P3_7_1.checked (bank 2 6) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1809_380)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_6_2359_0 receipt_2_6_2359_1 receipt_2_6_2360_0 receipt_2_6_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_3_6_2359_0 : fastPhase (bank 3 6).shape 179818 2359 7 1 1 1 0 = 10051312339914880601333415 :=
  phase_of_block (n := 396) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 6).shape) (A := 179818) (h := 2359) (r := 7) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,5788116794601520380142176), (128,3194534712977282224460384),
      (128,1061025838957477080384096), (12,7634993378600916346759)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_6_2359_1 : fastPhase (bank 3 6).shape 179818 2359 7 1 1 1 1 = 9995367540917469027604551 :=
  phase_of_block (n := 396) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 6).shape) (A := 179818) (h := 2359) (r := 7) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,5766428242309502563298016), (128,3176167982000869250824928),
      (128,1046316131669203746245344), (12,6455184937893467236263)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_6_2360_0 : fastPhase (bank 3 6).shape 179818 2360 7 1 1 1 0 = 10051378270726116260607957 :=
  phase_of_block (n := 396) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 6).shape) (A := 179818) (h := 2360) (r := 7) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,5788163097407730963246624), (128,3194551397721287268285984),
      (128,1061028774489696743755296), (12,7635001107401285320053)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_6_2360_1 : fastPhase (bank 3 6).shape 179818 2360 7 1 1 1 1 = 9995433129171942461975097 :=
  phase_of_block (n := 396) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 6).shape) (A := 179818) (h := 2360) (r := 7) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,5766474347727853174011936), (128,3176184561646410816563232),
      (128,1046319028298899745806368), (12,6455191498778725593561)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_3_6 : Checked (bank 3 6) 7 1 1 := by
  refine checked_from_values (bank 3 6) 7 1 1
    (P3_7_1.checked (bank 3 6) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_1809_395)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_6_2359_0 receipt_3_6_2359_1 receipt_3_6_2360_0 receipt_3_6_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_0_7_2359_0 : fastPhase (bank 0 7).shape 179818 2359 10 1 0 1 0 = 293146671187404124951586956 :=
  phase_of_block (n := 481) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 7).shape) (A := 179818) (h := 2359) (r := 10) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,142809870241073667244552192), (128,92173418804280466962296832),
      (128,47833151552411051739602178), (97,10330230589638939005135754)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_7_2359_1 : fastPhase (bank 0 7).shape 179818 2359 10 1 0 1 1 = 291828490479790534070068152 :=
  phase_of_block (n := 481) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 7).shape) (A := 179818) (h := 2359) (r := 10) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,142393905028524072796386240), (128,91806581160278912173364160),
      (128,47512267842666746502357074), (97,10115736448320802597960678)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_7_2360_0 : fastPhase (bank 0 7).shape 179818 2360 10 1 0 1 0 = 293148889829540973236799382 :=
  phase_of_block (n := 481) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 7).shape) (A := 179818) (h := 2360) (r := 10) (d := 1) (c := 0) (v := 1) (δ := 0) (start := 0)
      [
      (128,142811103302212485174998112), (128,92174085391381525430731872),
      (128,47833425687563811580675164), (97,10330275448383151050394234)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_0_7_2360_1 : fastPhase (bank 0 7).shape 179818 2360 10 1 0 1 1 = 291830701399773617464244450 :=
  phase_of_block (n := 481) (by decide +kernel)
    (MiscFast.from_k (s := (bank 0 7).shape) (A := 179818) (h := 2360) (r := 10) (d := 1) (c := 0) (v := 1) (δ := 1) (start := 0)
      [
      (128,142395135120196347349622880), (128,91807245479331760716435552),
      (128,47512540345106659147471371), (97,10115780455138850250714647)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_0_7 : Checked (bank 0 7) 10 0 1 := by
  refine checked_from_values (bank 0 7) 10 0 1
    (P3_7_1.checked (bank 0 7) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2285_480)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_0_7_2359_0 receipt_0_7_2359_1 receipt_0_7_2360_0 receipt_0_7_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_1_7_2359_0 : fastPhase (bank 1 7).shape 179818 2359 10 1 0 2 0 = 263309146915138806703823653 :=
  phase_of_block (n := 481) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 7).shape) (A := 179818) (h := 2359) (r := 10) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,128461283632278458491329952), (128,82748632099019896430366112),
      (128,42858631393028760777528324), (97,9240599790811691004599265)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_7_2359_1 : fastPhase (bank 1 7).shape 179818 2359 10 1 0 2 1 = 262122283928871151699866754 :=
  phase_of_block (n := 481) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 7).shape) (A := 179818) (h := 2359) (r := 10) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,128085128652927786976634080), (128,82418035054340932081792224),
      (128,42570485570570767434587358), (97,9048634651031665206853092)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_7_2360_0 : fastPhase (bank 1 7).shape 179818 2360 10 1 0 2 0 = 263311140328530904353994278 :=
  phase_of_block (n := 481) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 7).shape) (A := 179818) (h := 2360) (r := 10) (d := 1) (c := 0) (v := 2) (δ := 0) (start := 0)
      [
      (128,128462392832479601054096832), (128,82749230547247565324893632),
      (128,42858877029893786241274803), (97,9240639918909951733729011)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_1_7_2360_1 : fastPhase (bank 1 7).shape 179818 2360 10 1 0 2 1 = 262124270379388737999031854 :=
  phase_of_block (n := 481) (by decide +kernel)
    (MiscFast.from_k (s := (bank 1 7).shape) (A := 179818) (h := 2360) (r := 10) (d := 1) (c := 0) (v := 2) (δ := 1) (start := 0)
      [
      (128,128086235164802937714239040), (128,82418631457170668296652352),
      (128,42570729740809664015894544), (97,9048674016605467972245918)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_1_7 : Checked (bank 1 7) 10 0 2 := by
  refine checked_from_values (bank 1 7) 10 0 2
    (P3_7_1.checked (bank 1 7) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2285_480)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_1_7_2359_0 receipt_1_7_2359_1 receipt_1_7_2360_0 receipt_1_7_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_2_7_2359_0 : fastPhase (bank 2 7).shape 179818 2359 10 1 0 7 0 = 139018141037022638832256640 :=
  phase_of_block (n := 481) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 7).shape) (A := 179818) (h := 2359) (r := 10) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,68539217503527077618691360), (128,43521965885755780545305888),
      (128,22223452260932670215682314), (97,4733505386807110452577078)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_7_2359_1 : fastPhase (bank 2 7).shape 179818 2359 10 1 0 7 1 = 138380571788675020668060313 :=
  phase_of_block (n := 481) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 7).shape) (A := 179818) (h := 2359) (r := 10) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,68330893607180597065150816), (128,43343235575041423126864224),
      (128,22071633893156426184518085), (97,4634808713296574291527188)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_7_2360_0 : fastPhase (bank 2 7).shape 179818 2360 10 1 0 7 0 = 139019195754816313788667117 :=
  phase_of_block (n := 481) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 7).shape) (A := 179818) (h := 2360) (r := 10) (d := 1) (c := 0) (v := 7) (δ := 0) (start := 0)
      [
      (128,68539809417051430252196160), (128,43522280718598668194459968),
      (128,22223579672752552229698135), (97,4733525946413663112312854)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_2_7_2360_1 : fastPhase (bank 2 7).shape 179818 2360 10 1 0 7 1 = 138381622727780843415210994 :=
  phase_of_block (n := 481) (by decide +kernel)
    (MiscFast.from_k (s := (bank 2 7).shape) (A := 179818) (h := 2360) (r := 10) (d := 1) (c := 0) (v := 7) (δ := 1) (start := 0)
      [
      (128,68331484020147577127819648), (128,43343549296689935146039680),
      (128,22071760530381336754255775), (97,4634828880561994387095891)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_2_7 : Checked (bank 2 7) 10 0 7 := by
  refine checked_from_values (bank 2 7) 10 0 7
    (P3_7_1.checked (bank 2 7) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2285_480)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_2_7_2359_0 receipt_2_7_2359_1 receipt_2_7_2360_0 receipt_2_7_2360_1 (by decide +kernel) (by decide +kernel)

private theorem receipt_3_7_2359_0 : fastPhase (bank 3 7).shape 179818 2359 10 1 1 1 0 = 36114180695300802153943075 :=
  phase_of_block (n := 499) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 7).shape) (A := 179818) (h := 2359) (r := 10) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,17322618370408446801647392), (128,11244206499958642587551520),
      (128,5971267114922924700071712), (115,1576088710010788064672451)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_7_2359_1 : fastPhase (bank 3 7).shape 179818 2359 10 1 1 1 1 = 35954562133988071239071850 :=
  phase_of_block (n := 499) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 7).shape) (A := 179818) (h := 2359) (r := 10) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,17272759068906282993359136), (128,11200200051333472347777312),
      (128,5933588191357737920117024), (115,1548014822390577977818378)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_7_2360_0 : fastPhase (bank 3 7).shape 179818 2360 10 1 1 1 0 = 36114417236426962794405300 :=
  phase_of_block (n := 499) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 7).shape) (A := 179818) (h := 2360) (r := 10) (d := 1) (c := 1) (v := 1) (δ := 0) (start := 0)
      [
      (128,17322761099788718566802688), (128,11244273890066665997149440),
      (128,5971290264312235024336128), (115,1576091982259343206117044)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem receipt_3_7_2360_1 : fastPhase (bank 3 7).shape 179818 2360 10 1 1 1 1 = 35954797699239599467664805 :=
  phase_of_block (n := 499) (by decide +kernel)
    (MiscFast.from_k (s := (bank 3 7).shape) (A := 179818) (h := 2360) (r := 10) (d := 1) (c := 1) (v := 1) (δ := 1) (start := 0)
      [
      (128,17272901328028966613256768), (128,11200267146557133811771968),
      (128,5933611183736160443910720), (115,1548018040917338598725349)] (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem receipt_3_7 : Checked (bank 3 7) 10 1 1 := by
  refine checked_from_values (bank 3 7) 10 1 1
    (P3_7_1.checked (bank 3 7) rfl rfl rfl rfl rfl
      (by decide) (by decide) (by decide +kernel) (by decide) moment_2285_498)
    (by decide) (by decide) (by unfold WidthGuard; decide +kernel)
    (by decide) (by decide) receipt_3_7_2359_0 receipt_3_7_2359_1 receipt_3_7_2360_0 receipt_3_7_2360_1 (by decide +kernel) (by decide +kernel)

def group2_stage (i : Fin 3) : Fin 17 :=
  ⟨5+i.val, by have := i.isLt; omega⟩

theorem group2_checked (rect : Fin 4) (i : Fin 3) :
    Checked (bank rect (group2_stage i)) (reserve (group2_stage i))
      (excess rect) (seed rect) := by
  fin_cases i
  · fin_cases rect
    · exact receipt_0_5
    · exact receipt_1_5
    · exact receipt_2_5
    · exact receipt_3_5
  · fin_cases rect
    · exact receipt_0_6
    · exact receipt_1_6
    · exact receipt_2_6
    · exact receipt_3_6
  · fin_cases rect
    · exact receipt_0_7
    · exact receipt_1_7
    · exact receipt_2_7
    · exact receipt_3_7


end Lower6960.RescueSource

end Merged_R6960RescueSourceReceipt2

end ZMerged_R6960RescueSourceReceipt2

end

-- merged module: Opt6972MidPhase
section
set_option Elab.async true
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

/-!
Pure-`Nat` piecewise degree-5 Faulhaber exact evaluator for `compressedPhase`
(`Lower6960.RescueSource.fastPhase` and `Research6966.FarSourceArithmetic.fastPhase`).
Replaces O(J) `Int`-based `layerWidth` / `volume` loops with O(#pieces) exact degree-5
polynomial sums in `ZNat := ℕ × ℕ` (pure `Nat` arithmetic only), with a pure-`Nat`
`volN` single-point fallback for boundary points (`T < H` or `U < H`).
-/

namespace Opt6972MidPhase

open Finset
open K1_14 (Shape slots)
open Lower6960.HelperSource (phaseLayer compressedPhase)

/-! ### 1. Pure-`Nat` Signed Integer Pairs (`ZNat`) and Polynomials -/

abbrev ZNat := ℕ × ℕ

def zVal (x : ZNat) : ℤ := (x.1 : ℤ) - (x.2 : ℤ)

def zNat (n : ℕ) : ZNat := (n, 0)
def zNeg (x : ZNat) : ZNat := (x.2, x.1)
def zAdd (a b : ZNat) : ZNat := (Nat.add a.1 b.1, Nat.add a.2 b.2)
def zSub (a b : ZNat) : ZNat := (Nat.add a.1 b.2, Nat.add a.2 b.1)
def zMul (a b : ZNat) : ZNat :=
  (Nat.add (Nat.mul a.1 b.1) (Nat.mul a.2 b.2), Nat.add (Nat.mul a.1 b.2) (Nat.mul a.2 b.1))
def zScale (k : ℕ) (a : ZNat) : ZNat := (Nat.mul k a.1, Nat.mul k a.2)

private theorem zNat_val (n : ℕ) : zVal (zNat n) = (n : ℤ) := by
  unfold zVal zNat; simp
private theorem zNeg_val (x : ZNat) : zVal (zNeg x) = -zVal x := by
  unfold zVal zNeg; ring
private theorem zAdd_val (a b : ZNat) : zVal (zAdd a b) = zVal a + zVal b := by
  unfold zVal zAdd; simp only [Nat.add_eq, Nat.cast_add]; ring
private theorem zSub_val (a b : ZNat) : zVal (zSub a b) = zVal a - zVal b := by
  unfold zVal zSub; simp only [Nat.add_eq, Nat.cast_add]; ring
private theorem zMul_val (a b : ZNat) : zVal (zMul a b) = zVal a * zVal b := by
  unfold zVal zMul; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]; ring
private theorem zScale_val (k : ℕ) (a : ZNat) : zVal (zScale k a) = (k : ℤ) * zVal a := by
  unfold zVal zScale; simp only [Nat.mul_eq, Nat.cast_mul]; ring

/-- Pure-`Nat` Faulhaber prefix sums `(∑ k^0, ..., ∑ k^5)` for `k ∈ [0, N)`. -/
def faulhaber6 (N : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  cond (Nat.beq N 0) (0, 0, 0, 0, 0, 0)
    (let m := Nat.sub N 1
     let mn := Nat.mul m N
     let m21 := Nat.add (Nat.mul 2 m) 1
     let s1 := Nat.div mn 2
     let s2 := Nat.div (Nat.mul mn m21) 6
     let s3 := Nat.mul s1 s1
     let m2 := Nat.mul m m
     let s4 := Nat.div (Nat.mul (Nat.mul mn m21) (Nat.sub (Nat.add (Nat.mul 3 m2) (Nat.mul 3 m)) 1)) 30
     let s5 := Nat.div (Nat.mul (Nat.mul mn mn) (Nat.sub (Nat.add (Nat.mul 2 m2) (Nat.mul 2 m)) 1)) 12
     (N, s1, s2, s3, s4, s5))

private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private theorem faulhaber6_eq (N : ℕ) :
    let f := faulhaber6 N
    f.1 = ∑ k ∈ range N, 1 ∧
    f.2.1 = ∑ k ∈ range N, k ∧
    f.2.2.1 = ∑ k ∈ range N, k ^ 2 ∧
    f.2.2.2.1 = ∑ k ∈ range N, k ^ 3 ∧
    f.2.2.2.2.1 = ∑ k ∈ range N, k ^ 4 ∧
    f.2.2.2.2.2 = ∑ k ∈ range N, k ^ 5 := by
  induction N with
  | zero => simp [faulhaber6]
  | succ n ih =>
    cases n with
    | zero =>
      simp [faulhaber6]
      decide
    | succ m =>
      have hf : faulhaber6 (m + 2) =
          (m + 2,
           (m + 1) * (m + 2) / 2,
           (m + 1) * (m + 2) * (2 * (m + 1) + 1) / 6,
           ((m + 1) * (m + 2) / 2) * ((m + 1) * (m + 2) / 2),
           (m + 1) * (m + 2) * (2 * (m + 1) + 1) * (3 * ((m + 1) * (m + 1)) + 3 * (m + 1) - 1) / 30,
           ((m + 1) * (m + 2)) * ((m + 1) * (m + 2)) * (2 * ((m + 1) * (m + 1)) + 2 * (m + 1) - 1) / 12) := by
        unfold faulhaber6
        simp [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
      have hfm : faulhaber6 (m + 1) =
          (m + 1,
           m * (m + 1) / 2,
           m * (m + 1) * (2 * m + 1) / 6,
           (m * (m + 1) / 2) * (m * (m + 1) / 2),
           m * (m + 1) * (2 * m + 1) * (3 * (m * m) + 3 * m - 1) / 30,
           (m * (m + 1)) * (m * (m + 1)) * (2 * (m * m) + 2 * m - 1) / 12) := by
        unfold faulhaber6
        simp [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
      rw [hfm] at ih
      rw [hf]
      dsimp only at ih ⊢
      rcases ih with ⟨h0, h1, h2, h3, h4, h5⟩
      have hd2 : 2 ∣ m * (m + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
      have hd2' : 2 ∣ (m + 1) * (m + 2) := even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1))
      have hd6 : 6 ∣ m * (m + 1) * (2 * m + 1) := by
        have hmod : m * (m + 1) * (2 * m + 1) % 6 = 0 := by
          have : m % 6 < 6 := Nat.mod_lt m (by decide)
          have h1' : (m * (m + 1) * (2 * m + 1)) % 6 =
              ((m % 6) * ((m % 6) + 1) * (2 * (m % 6) + 1)) % 6 := by
            simp [Nat.mul_mod, Nat.add_mod]
          rw [h1']; revert this; generalize m % 6 = r; intro hr; interval_cases r <;> decide
        exact Nat.dvd_of_mod_eq_zero hmod
      have hd6' : 6 ∣ (m + 1) * (m + 2) * (2 * (m + 1) + 1) := by
        have hmod : (m + 1) * (m + 2) * (2 * (m + 1) + 1) % 6 = 0 := by
          have : (m + 1) % 6 < 6 := Nat.mod_lt (m + 1) (by decide)
          have h1' : ((m + 1) * (m + 2) * (2 * (m + 1) + 1)) % 6 =
              (((m + 1) % 6) * (((m + 1) % 6) + 1) * (2 * ((m + 1) % 6) + 1)) % 6 := by
            simp [Nat.mul_mod, Nat.add_mod, show m + 2 = (m + 1) + 1 by omega]
          rw [h1']; revert this; generalize (m + 1) % 6 = r; intro hr; interval_cases r <;> decide
        exact Nat.dvd_of_mod_eq_zero hmod
      have hd30 : 30 ∣ m * (m + 1) * (2 * m + 1) * (3 * (m * m) + 3 * m - 1) := by
        cases m with
        | zero => simp
        | succ k =>
          have hpos : 1 ≤ 3 * ((k + 1) * (k + 1)) + 3 * (k + 1) := by nlinarith
          have hz : (30 : ℤ) ∣ (k + 1 : ℤ) * (k + 2) * (2 * (k + 1) + 1) *
              (3 * ((k + 1) * (k + 1)) + 3 * (k + 1) - 1) := by
            have hmod : ((k + 1 : ℤ) * (k + 2) * (2 * (k + 1) + 1) *
                (3 * ((k + 1) * (k + 1)) + 3 * (k + 1) - 1)) % 30 = 0 := by
              have hrem : ((k + 1 : ℤ) % 30) ∈ Finset.Ico (0 : ℤ) 30 := by
                simp only [Finset.mem_Ico]; exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
              have heq : ((k + 1 : ℤ) * (k + 2) * (2 * (k + 1) + 1) *
                  (3 * ((k + 1) * (k + 1)) + 3 * (k + 1) - 1)) % 30 =
                (((k + 1 : ℤ) % 30) * (((k + 1 : ℤ) % 30) + 1) * (2 * ((k + 1 : ℤ) % 30) + 1) *
                  (3 * (((k + 1 : ℤ) % 30) * ((k + 1 : ℤ) % 30)) + 3 * ((k + 1 : ℤ) % 30) - 1)) % 30 := by
                have h2eq : (k + 2 : ℤ) = (k + 1 : ℤ) + 1 := by ring
                rw [h2eq]
                simp [Int.mul_emod, Int.add_emod, Int.sub_emod]
              rw [heq]
              revert hrem; generalize (k + 1 : ℤ) % 30 = r; intro hr
              simp only [Finset.mem_Ico] at hr
              obtain ⟨hr0, hr1⟩ := hr
              interval_cases r <;> decide
            exact Int.dvd_of_emod_eq_zero hmod
          exact Int.ofNat_dvd.mp (by
            convert hz using 1
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpos]
            push_cast; ring)
      have hd30' : 30 ∣ (m + 1) * (m + 2) * (2 * (m + 1) + 1) *
          (3 * ((m + 1) * (m + 1)) + 3 * (m + 1) - 1) := by
        have hpos : 1 ≤ 3 * ((m + 1) * (m + 1)) + 3 * (m + 1) := by nlinarith
        have hz : (30 : ℤ) ∣ (m + 1 : ℤ) * (m + 2) * (2 * (m + 1) + 1) *
            (3 * ((m + 1) * (m + 1)) + 3 * (m + 1) - 1) := by
          have hmod : ((m + 1 : ℤ) * (m + 2) * (2 * (m + 1) + 1) *
              (3 * ((m + 1) * (m + 1)) + 3 * (m + 1) - 1)) % 30 = 0 := by
            have hrem : ((m + 1 : ℤ) % 30) ∈ Finset.Ico (0 : ℤ) 30 := by
              simp only [Finset.mem_Ico]; exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
            have heq : ((m + 1 : ℤ) * (m + 2) * (2 * (m + 1) + 1) *
                (3 * ((m + 1) * (m + 1)) + 3 * (m + 1) - 1)) % 30 =
              (((m + 1 : ℤ) % 30) * (((m + 1 : ℤ) % 30) + 1) * (2 * ((m + 1 : ℤ) % 30) + 1) *
                (3 * (((m + 1 : ℤ) % 30) * ((m + 1 : ℤ) % 30)) + 3 * ((m + 1 : ℤ) % 30) - 1)) % 30 := by
              have h2eq : (m + 2 : ℤ) = (m + 1 : ℤ) + 1 := by ring
              rw [h2eq]
              simp [Int.mul_emod, Int.add_emod, Int.sub_emod]
            rw [heq]
            revert hrem; generalize (m + 1 : ℤ) % 30 = r; intro hr
            simp only [Finset.mem_Ico] at hr
            obtain ⟨hr0, hr1⟩ := hr
            interval_cases r <;> decide
          exact Int.dvd_of_emod_eq_zero hmod
        exact Int.ofNat_dvd.mp (by
          convert hz using 1
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpos]
          push_cast; ring)
      have hd12 : 12 ∣ m * (m + 1) * (m * (m + 1)) * (2 * (m * m) + 2 * m - 1) := by
        cases m with
        | zero => simp
        | succ k =>
          have hpos : 1 ≤ 2 * ((k + 1) * (k + 1)) + 2 * (k + 1) := by nlinarith
          have hz : (12 : ℤ) ∣ (k + 1 : ℤ) * (k + 2) * ((k + 1) * (k + 2)) *
              (2 * ((k + 1) * (k + 1)) + 2 * (k + 1) - 1) := by
            have hmod : ((k + 1 : ℤ) * (k + 2) * ((k + 1) * (k + 2)) *
                (2 * ((k + 1) * (k + 1)) + 2 * (k + 1) - 1)) % 12 = 0 := by
              have hrem : ((k + 1 : ℤ) % 12) ∈ Finset.Ico (0 : ℤ) 12 := by
                simp only [Finset.mem_Ico]; exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
              have heq : ((k + 1 : ℤ) * (k + 2) * ((k + 1) * (k + 2)) *
                  (2 * ((k + 1) * (k + 1)) + 2 * (k + 1) - 1)) % 12 =
                (((k + 1 : ℤ) % 12) * (((k + 1 : ℤ) % 12) + 1) * (((k + 1 : ℤ) % 12) * (((k + 1 : ℤ) % 12) + 1)) *
                  (2 * (((k + 1 : ℤ) % 12) * ((k + 1 : ℤ) % 12)) + 2 * ((k + 1 : ℤ) % 12) - 1)) % 12 := by
                have h2eq : (k + 2 : ℤ) = (k + 1 : ℤ) + 1 := by ring
                rw [h2eq]
                simp [Int.mul_emod, Int.add_emod, Int.sub_emod]
              rw [heq]
              revert hrem; generalize (k + 1 : ℤ) % 12 = r; intro hr
              simp only [Finset.mem_Ico] at hr
              obtain ⟨hr0, hr1⟩ := hr
              interval_cases r <;> decide
            exact Int.dvd_of_emod_eq_zero hmod
          exact Int.ofNat_dvd.mp (by
            convert hz using 1
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpos]
            push_cast; ring)
      have hd12' : 12 ∣ (m + 1) * (m + 2) * ((m + 1) * (m + 2)) *
          (2 * ((m + 1) * (m + 1)) + 2 * (m + 1) - 1) := by
        have hpos : 1 ≤ 2 * ((m + 1) * (m + 1)) + 2 * (m + 1) := by nlinarith
        have hz : (12 : ℤ) ∣ (m + 1 : ℤ) * (m + 2) * ((m + 1) * (m + 2)) *
            (2 * ((m + 1) * (m + 1)) + 2 * (m + 1) - 1) := by
          have hmod : ((m + 1 : ℤ) * (m + 2) * ((m + 1) * (m + 2)) *
              (2 * ((m + 1) * (m + 1)) + 2 * (m + 1) - 1)) % 12 = 0 := by
            have hrem : ((m + 1 : ℤ) % 12) ∈ Finset.Ico (0 : ℤ) 12 := by
              simp only [Finset.mem_Ico]; exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
            have heq : ((m + 1 : ℤ) * (m + 2) * ((m + 1) * (m + 2)) *
                (2 * ((m + 1) * (m + 1)) + 2 * (m + 1) - 1)) % 12 =
              (((m + 1 : ℤ) % 12) * (((m + 1 : ℤ) % 12) + 1) * (((m + 1 : ℤ) % 12) * (((m + 1 : ℤ) % 12) + 1)) *
                (2 * (((m + 1 : ℤ) % 12) * ((m + 1 : ℤ) % 12)) + 2 * ((m + 1 : ℤ) % 12) - 1)) % 12 := by
              have h2eq : (m + 2 : ℤ) = (m + 1 : ℤ) + 1 := by ring
              rw [h2eq]
              simp [Int.mul_emod, Int.add_emod, Int.sub_emod]
            rw [heq]
            revert hrem; generalize (m + 1 : ℤ) % 12 = r; intro hr
            simp only [Finset.mem_Ico] at hr
            obtain ⟨hr0, hr1⟩ := hr
            interval_cases r <;> decide
          exact Int.dvd_of_emod_eq_zero hmod
        exact Int.ofNat_dvd.mp (by
          convert hz using 1
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpos]
          push_cast; ring)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · rw [sum_range_succ, ← h1]
        have hmul := Nat.div_mul_cancel hd2
        have hmul' := Nat.div_mul_cancel hd2'
        nlinarith
      · rw [sum_range_succ, ← h2]
        have hmul := Nat.div_mul_cancel hd6
        have hmul' := Nat.div_mul_cancel hd6'
        nlinarith
      · rw [sum_range_succ, ← h3]
        have hmul := Nat.div_mul_cancel hd2
        have hmul' := Nat.div_mul_cancel hd2'
        have h1' : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by nlinarith
        rw [h1']
        nlinarith
      · rw [sum_range_succ, ← h4]
        have hmul := Nat.div_mul_cancel hd30
        have hmul' := Nat.div_mul_cancel hd30'
        cases m with
        | zero => decide
        | succ k =>
          have hp1 : 1 ≤ 3 * ((k + 1) * (k + 1)) + 3 * (k + 1) := by nlinarith
          have hp2 : 1 ≤ 3 * ((k + 2) * (k + 2)) + 3 * (k + 2) := by nlinarith
          zify [hp1, hp2] at hmul hmul' ⊢
          nlinarith
      · rw [sum_range_succ, ← h5]
        have hmul := Nat.div_mul_cancel hd12
        have hmul' := Nat.div_mul_cancel hd12'
        cases m with
        | zero => decide
        | succ k =>
          have hp1 : 1 ≤ 2 * ((k + 1) * (k + 1)) + 2 * (k + 1) := by nlinarith
          have hp2 : 1 ≤ 2 * ((k + 2) * (k + 2)) + 2 * (k + 2) := by nlinarith
          zify [hp1, hp2] at hmul hmul' ⊢
          nlinarith

/-! ### 2. Exact Degree-5 Polynomial Evaluation on `[k0, k1)` -/

structure Poly1 where
  c0 : ZNat
  c1 : ZNat

structure Poly2 where
  c0 : ZNat
  c1 : ZNat
  c2 : ZNat

structure Poly3 where
  c0 : ZNat
  c1 : ZNat
  c2 : ZNat
  c3 : ZNat

structure Poly5 where
  c0 : ZNat
  c1 : ZNat
  c2 : ZNat
  c3 : ZNat
  c4 : ZNat
  c5 : ZNat

def p1Eval (p : Poly1) (x : ℤ) : ℤ := zVal p.c0 + zVal p.c1 * x
def p2Eval (p : Poly2) (x : ℤ) : ℤ := zVal p.c0 + zVal p.c1 * x + zVal p.c2 * x ^ 2
def p3Eval (p : Poly3) (x : ℤ) : ℤ :=
  zVal p.c0 + zVal p.c1 * x + zVal p.c2 * x ^ 2 + zVal p.c3 * x ^ 3
def p5Eval (p : Poly5) (x : ℤ) : ℤ :=
  zVal p.c0 + zVal p.c1 * x + zVal p.c2 * x ^ 2 + zVal p.c3 * x ^ 3 +
    zVal p.c4 * x ^ 4 + zVal p.c5 * x ^ 5

def p1Add (a b : Poly1) : Poly1 := ⟨zAdd a.c0 b.c0, zAdd a.c1 b.c1⟩
def p1Sub (a b : Poly1) : Poly1 := ⟨zSub a.c0 b.c0, zSub a.c1 b.c1⟩
def p1Scale (k : ZNat) (a : Poly1) : Poly1 := ⟨zMul k a.c0, zMul k a.c1⟩
def p1Mul (a b : Poly1) : Poly2 :=
  ⟨zMul a.c0 b.c0, zAdd (zMul a.c0 b.c1) (zMul a.c1 b.c0), zMul a.c1 b.c1⟩
def p2Mul1 (a : Poly2) (b : Poly1) : Poly3 :=
  ⟨zMul a.c0 b.c0,
   zAdd (zMul a.c0 b.c1) (zMul a.c1 b.c0),
   zAdd (zMul a.c1 b.c1) (zMul a.c2 b.c0),
   zMul a.c2 b.c1⟩
def p3Add (a b : Poly3) : Poly3 :=
  ⟨zAdd a.c0 b.c0, zAdd a.c1 b.c1, zAdd a.c2 b.c2, zAdd a.c3 b.c3⟩
def p3ScaleN (k : ℕ) (a : Poly3) : Poly3 :=
  ⟨zScale k a.c0, zScale k a.c1, zScale k a.c2, zScale k a.c3⟩
def p3ScaleZ (k : ZNat) (a : Poly3) : Poly3 :=
  ⟨zMul k a.c0, zMul k a.c1, zMul k a.c2, zMul k a.c3⟩
def p3SubConst (Hcub : ℕ) (a : Poly3) : Poly3 :=
  ⟨zSub (zNat Hcub) a.c0, zNeg a.c1, zNeg a.c2, zNeg a.c3⟩
def p2Mul3 (a : Poly2) (b : Poly3) : Poly5 :=
  ⟨zMul a.c0 b.c0,
   zAdd (zMul a.c0 b.c1) (zMul a.c1 b.c0),
   zAdd (zAdd (zMul a.c0 b.c2) (zMul a.c1 b.c1)) (zMul a.c2 b.c0),
   zAdd (zAdd (zMul a.c0 b.c3) (zMul a.c1 b.c2)) (zMul a.c2 b.c1),
   zAdd (zMul a.c1 b.c3) (zMul a.c2 b.c2),
   zMul a.c2 b.c3⟩

private theorem p1Add_eval (a b : Poly1) (x : ℤ) : p1Eval (p1Add a b) x = p1Eval a x + p1Eval b x := by
  simp only [p1Eval, p1Add, zAdd_val]; ring
private theorem p1Sub_eval (a b : Poly1) (x : ℤ) : p1Eval (p1Sub a b) x = p1Eval a x - p1Eval b x := by
  simp only [p1Eval, p1Sub, zSub_val]; ring
private theorem p1Scale_eval (k : ZNat) (a : Poly1) (x : ℤ) :
    p1Eval (p1Scale k a) x = zVal k * p1Eval a x := by
  simp only [p1Eval, p1Scale, zMul_val]; ring
private theorem p1Mul_eval (a b : Poly1) (x : ℤ) : p2Eval (p1Mul a b) x = p1Eval a x * p1Eval b x := by
  simp only [p2Eval, p1Eval, p1Mul, zAdd_val, zMul_val]; ring
private theorem p2Mul1_eval (a : Poly2) (b : Poly1) (x : ℤ) :
    p3Eval (p2Mul1 a b) x = p2Eval a x * p1Eval b x := by
  simp only [p3Eval, p2Eval, p1Eval, p2Mul1, zAdd_val, zMul_val]; ring
private theorem p3Add_eval (a b : Poly3) (x : ℤ) : p3Eval (p3Add a b) x = p3Eval a x + p3Eval b x := by
  simp only [p3Eval, p3Add, zAdd_val]; ring
private theorem p3ScaleN_eval (k : ℕ) (a : Poly3) (x : ℤ) :
    p3Eval (p3ScaleN k a) x = (k : ℤ) * p3Eval a x := by
  simp only [p3Eval, p3ScaleN, zScale_val]; ring
private theorem p3ScaleZ_eval (k : ZNat) (a : Poly3) (x : ℤ) :
    p3Eval (p3ScaleZ k a) x = zVal k * p3Eval a x := by
  simp only [p3Eval, p3ScaleZ, zMul_val]; ring
private theorem p3SubConst_eval (Hcub : ℕ) (a : Poly3) (x : ℤ) :
    p3Eval (p3SubConst Hcub a) x = (Hcub : ℤ) - p3Eval a x := by
  simp only [p3Eval, p3SubConst, zSub_val, zNat_val, zNeg_val]; ring
private theorem p2Mul3_eval (a : Poly2) (b : Poly3) (x : ℤ) :
    p5Eval (p2Mul3 a b) x = p2Eval a x * p3Eval b x := by
  simp only [p5Eval, p2Eval, p3Eval, p2Mul3, zAdd_val, zMul_val]; ring

/-- Pure-`Nat` sum `∑_{k ∈ [k0, k1)} p(k)` divided by `24`. -/
def sumPoly5Div24 (k0 k1 : ℕ) (p : Poly5) : ℕ :=
  let a := faulhaber6 k1
  let b := faulhaber6 k0
  let d0 := Nat.sub a.1 b.1
  let d1 := Nat.sub a.2.1 b.2.1
  let d2 := Nat.sub a.2.2.1 b.2.2.1
  let d3 := Nat.sub a.2.2.2.1 b.2.2.2.1
  let d4 := Nat.sub a.2.2.2.2.1 b.2.2.2.2.1
  let d5 := Nat.sub a.2.2.2.2.2 b.2.2.2.2.2
  let tot :=
    zAdd (zScale d0 p.c0)
      (zAdd (zScale d1 p.c1)
        (zAdd (zScale d2 p.c2)
          (zAdd (zScale d3 p.c3)
            (zAdd (zScale d4 p.c4) (zScale d5 p.c5)))))
  Nat.div (Nat.sub tot.1 tot.2) 24

private theorem sum_Ico_pow_sub (k0 k1 e : ℕ) (hle : k0 ≤ k1) :
    (∑ k ∈ range k1, k ^ e) - (∑ k ∈ range k0, k ^ e) = ∑ k ∈ Ico k0 k1, k ^ e := by
  rw [← sum_range_add_sum_Ico (fun k => k ^ e) hle, Nat.add_sub_cancel_left]

private theorem sumPoly5Div24_eq (k0 k1 : ℕ) (hle : k0 ≤ k1) (p : Poly5) (S : ℕ)
    (hS : (24 * S : ℤ) = ∑ k ∈ Ico k0 k1, p5Eval p (k : ℤ)) :
    sumPoly5Div24 k0 k1 p = S := by
  have ha := faulhaber6_eq k1
  have hb := faulhaber6_eq k0
  have hsub0 : (faulhaber6 k1).1 - (faulhaber6 k0).1 = ∑ k ∈ Ico k0 k1, (1 : ℕ) := by
    rw [ha.1, hb.1, ← sum_range_add_sum_Ico _ hle, Nat.add_sub_cancel_left]
  have hsub1 : (faulhaber6 k1).2.1 - (faulhaber6 k0).2.1 = ∑ k ∈ Ico k0 k1, k := by
    rw [ha.2.1, hb.2.1, ← sum_range_add_sum_Ico _ hle, Nat.add_sub_cancel_left]
  have hsub2 : (faulhaber6 k1).2.2.1 - (faulhaber6 k0).2.2.1 = ∑ k ∈ Ico k0 k1, k ^ 2 := by
    rw [ha.2.2.1, hb.2.2.1, sum_Ico_pow_sub k0 k1 2 hle]
  have hsub3 : (faulhaber6 k1).2.2.2.1 - (faulhaber6 k0).2.2.2.1 = ∑ k ∈ Ico k0 k1, k ^ 3 := by
    rw [ha.2.2.2.1, hb.2.2.2.1, sum_Ico_pow_sub k0 k1 3 hle]
  have hsub4 : (faulhaber6 k1).2.2.2.2.1 - (faulhaber6 k0).2.2.2.2.1 = ∑ k ∈ Ico k0 k1, k ^ 4 := by
    rw [ha.2.2.2.2.1, hb.2.2.2.2.1, sum_Ico_pow_sub k0 k1 4 hle]
  have hsub5 : (faulhaber6 k1).2.2.2.2.2 - (faulhaber6 k0).2.2.2.2.2 = ∑ k ∈ Ico k0 k1, k ^ 5 := by
    rw [ha.2.2.2.2.2, hb.2.2.2.2.2, sum_Ico_pow_sub k0 k1 5 hle]
  unfold sumPoly5Div24
  dsimp only
  set tot := zAdd (zScale (Nat.sub (faulhaber6 k1).1 (faulhaber6 k0).1) p.c0)
    (zAdd (zScale (Nat.sub (faulhaber6 k1).2.1 (faulhaber6 k0).2.1) p.c1)
      (zAdd (zScale (Nat.sub (faulhaber6 k1).2.2.1 (faulhaber6 k0).2.2.1) p.c2)
        (zAdd (zScale (Nat.sub (faulhaber6 k1).2.2.2.1 (faulhaber6 k0).2.2.2.1) p.c3)
          (zAdd (zScale (Nat.sub (faulhaber6 k1).2.2.2.2.1 (faulhaber6 k0).2.2.2.2.1) p.c4)
            (zScale (Nat.sub (faulhaber6 k1).2.2.2.2.2 (faulhaber6 k0).2.2.2.2.2) p.c5)))))
  have htot : zVal tot = (24 * S : ℤ) := by
    rw [hS]
    simp only [tot, zAdd_val, zScale_val, Nat.sub_eq, hsub0, hsub1, hsub2, hsub3, hsub4, hsub5,
      p5Eval, sum_add_distrib, ← mul_sum, ← sum_mul]
    simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_one, sum_const, smul_eq_mul, mul_one]
    ring
  unfold zVal at htot
  have hge : tot.2 ≤ tot.1 := by omega
  have hdiff : tot.1 - tot.2 = 24 * S := by omega
  simp only [Nat.sub_eq, nat_div_eq, hdiff]
  omega

/-- Build the degree-5 polynomial for `24 * fastLayer(i)` on a piece with `U(i) = U0 - uc*i`. -/
def layerPoly5 (u0 v C0 h D L0 d H U0 uc : ℕ) : Poly5 :=
  let S : Poly2 := p1Mul ⟨zNat (Nat.add u0 1), (0, v)⟩ ⟨zNat (Nat.add u0 2), (0, v)⟩
  let C : Poly1 := ⟨zNat C0, (0, Nat.mul 2 h)⟩
  let L : Poly1 := ⟨zNat L0, zNat d⟩
  let U : Poly1 := ⟨zNat U0, (0, uc)⟩
  let z : Poly1 := p1Sub (p1Scale (zNat 2) C) (p1Scale (zNat D) (p1Sub U ⟨zNat 1, zNat 0⟩))
  let w : ZNat := (2, D)
  let p0 : Poly2 := p1Mul U z
  let p1 : Poly1 := p1Sub (p1Scale w U) z
  let p2 : ZNat := (D, 2)
  let s0 : Poly1 := p1Sub ⟨zNat H, zNat 0⟩ L
  let s1_2 : Poly2 := p1Mul s0 (p1Add ⟨(H, 1), zNat 0⟩ L)
  let L_m1 : Poly1 := p1Sub L ⟨zNat 1, zNat 0⟩
  let L2_m1 : Poly1 := p1Sub (p1Scale (zNat 2) L) ⟨zNat 1, zNat 0⟩
  let Lcub : Poly3 := p2Mul1 (p1Mul L L_m1) L2_m1
  let Hcub : ℕ := Nat.mul (Nat.mul H (Nat.sub H 1)) (Nat.sub (Nat.mul 2 H) 1)
  let s2_6 : Poly3 := p3SubConst Hcub Lcub
  let W12 : Poly3 :=
    p3Add (p3Add (p3ScaleN 6 (p2Mul1 p0 s0)) (p3ScaleN 3 (p2Mul1 s1_2 p1))) (p3ScaleZ p2 s2_6)
  p2Mul3 S W12

private theorem sum_range_sq_6 (n : ℕ) :
    6 * (∑ k ∈ range n, (k : ℤ) ^ 2) = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast; ring

private theorem sum_range_id_2 (n : ℕ) :
    2 * (∑ k ∈ range n, (k : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast; ring

private theorem W12_eval_eq (C D L H U : ℕ) (hLH : L ≤ H) (hHU : H ≤ U) (hHpos : 1 ≤ H) :
    12 * (∑ j ∈ Ico L H, ∑ q ∈ Ico j U, ((C : ℤ) + (j : ℤ) - (D : ℤ) * (q : ℤ))) =
      let z : ℤ := 2 * (C : ℤ) - (D : ℤ) * ((U : ℤ) - 1)
      let w : ℤ := 2 - (D : ℤ)
      6 * ((U : ℤ) * z) * ((H : ℤ) - L) +
      3 * ((U : ℤ) * w - z) * (((H : ℤ) - L) * ((H : ℤ) + L - 1)) +
      ((D : ℤ) - 2) * (((H : ℤ) * ((H : ℤ) - 1) * (2 * (H : ℤ) - 1)) -
        ((L : ℤ) * ((L : ℤ) - 1) * (2 * (L : ℤ) - 1))) := by
  have hinner (j : ℕ) (hj : j ∈ Ico L H) :
      2 * (∑ q ∈ Ico j U, ((C : ℤ) + j - (D : ℤ) * q)) =
        ((U : ℤ) - j) * (2 * (C : ℤ) - (D : ℤ) * ((U : ℤ) - 1) + (2 - (D : ℤ)) * j) := by
    have hjU : j ≤ U := (mem_Ico.mp hj).2.le.trans hHU
    have hsplit : ∑ q ∈ Ico j U, ((C : ℤ) + j - (D : ℤ) * q) =
        ((U : ℤ) - j) * ((C : ℤ) + j) - (D : ℤ) * (∑ q ∈ Ico j U, (q : ℤ)) := by
      rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hjU, ← mul_sum]
    have hq : 2 * (∑ q ∈ Ico j U, (q : ℤ)) = (U : ℤ) * ((U : ℤ) - 1) - (j : ℤ) * ((j : ℤ) - 1) := by
      have hr := sum_range_add_sum_Ico (fun q => (q : ℤ)) hjU
      have h1 := sum_range_id_2 U
      have h2 := sum_range_id_2 j
      linarith
    calc 2 * (∑ q ∈ Ico j U, ((C : ℤ) + j - (D : ℤ) * q))
        = 2 * ((U : ℤ) - j) * ((C : ℤ) + j) - (D : ℤ) * (2 * (∑ q ∈ Ico j U, (q : ℤ))) := by
          rw [hsplit]; ring
      _ = 2 * ((U : ℤ) - j) * ((C : ℤ) + j) - (D : ℤ) * ((U : ℤ) * ((U : ℤ) - 1) - (j : ℤ) * ((j : ℤ) - 1)) := by
          rw [hq]
      _ = ((U : ℤ) - j) * (2 * (C : ℤ) - (D : ℤ) * ((U : ℤ) - 1) + (2 - (D : ℤ)) * j) := by ring
  have hS0 : (∑ j ∈ Ico L H, (1 : ℤ)) = (H : ℤ) - L := by
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hLH]
  have hS1 : 2 * (∑ j ∈ Ico L H, (j : ℤ)) = ((H : ℤ) - L) * ((H : ℤ) + L - 1) := by
    have hr := sum_range_add_sum_Ico (fun j => (j : ℤ)) hLH
    have h1 := sum_range_id_2 H
    have h2 := sum_range_id_2 L
    linarith
  have hS2 : 6 * (∑ j ∈ Ico L H, (j : ℤ) ^ 2) =
      (H : ℤ) * ((H : ℤ) - 1) * (2 * (H : ℤ) - 1) - (L : ℤ) * ((L : ℤ) - 1) * (2 * (L : ℤ) - 1) := by
    have hr := sum_range_add_sum_Ico (fun j => (j : ℤ) ^ 2) hLH
    have h1 := sum_range_sq_6 H
    have h2 := sum_range_sq_6 L
    linarith
  set z : ℤ := 2 * (C : ℤ) - (D : ℤ) * ((U : ℤ) - 1)
  set w : ℤ := 2 - (D : ℤ)
  have hrewrite :
      12 * (∑ j ∈ Ico L H, ∑ q ∈ Ico j U, ((C : ℤ) + j - (D : ℤ) * q)) =
      6 * (∑ j ∈ Ico L H, (((U : ℤ) * z) * 1 + ((U : ℤ) * w - z) * j + ((D : ℤ) - 2) * j ^ 2)) := by
    rw [show (12 : ℤ) = 6 * 2 by norm_num, mul_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [hinner j hj]
    dsimp only [z, w]
    ring
  rw [hrewrite, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  linear_combination 6 * ((U : ℤ) * z) * hS0 + 3 * ((U : ℤ) * w - z) * hS1 + ((D : ℤ) - 2) * hS2

private theorem layerPoly5_eval_eq (s : Shape) (A h r d c v δ U0 uc i : ℕ)
    (hu0 : δ * v ≤ s.U) (huv : (i + δ) * v ≤ s.U)
    (hC0 : 2 * h * r ≤ s.m * A) (hCi : 2 * h * (r + i) < s.m * A)
    (hJ : s.J < 131071 - h)
    (hLH : (i + δ) * d ≤ s.J + 1)
    (hUi : uc * i ≤ U0) (hHU : s.J + 1 ≤ U0 - uc * i)
    (hUmatch : ∀ j ∈ Ico ((i + δ) * d) (s.J + 1),
      min (s.B + 1 - (i + δ) * c) ((s.m * A - 2 * h * (r + i) - 1 + j) / (131071 - h) + 1) = U0 - uc * i) :
    p5Eval (layerPoly5 (s.U - δ * v) v (s.m * A - 2 * h * r) h (131071 - h) (δ * d) d (s.J + 1) U0 uc) (i : ℤ) =
      (24 * phaseLayer s A h r d c v δ i : ℤ) := by
  have hDpos : 0 < 131071 - h := by omega
  have hCpos : 0 < s.m * A - 2 * h * (r + i) := by omega
  set C := s.m * A - 2 * h * (r + i)
  set D := 131071 - h
  set L := (i + δ) * d
  set H := s.J + 1
  set R := s.B + 1 - (i + δ) * c
  set U := U0 - uc * i
  -- Rewrite phaseLayer as slots * double sum
  have hphase : (phaseLayer s A h r d c v δ i : ℤ) =
      (slots s.U ((i + δ) * v) : ℤ) *
        (∑ j ∈ Ico L H, ∑ q ∈ Ico j U, ((C : ℤ) + (j : ℤ) - (D : ℤ) * (q : ℤ))) := by
    unfold phaseLayer
    rw [P1_7_1_3.evaluate_eq]
    have hsum_nat : (∑ a ∈ range (s.J + 1 - L), Lower6960.HelperSource.column s A h r c i δ (L + a)) =
        ∑ j ∈ Ico L H, ∑ q ∈ Ico j R, (C + j - q * D) := by
      rw [← sum_Ico_eq_sum_range]
      apply sum_congr rfl
      intro j _
      rw [Lower6960.HelperSource.column_eq]
      apply sum_congr rfl
      intro q _
      dsimp only [C, D]; omega
    change ((slots s.U ((i + δ) * v) * ∑ a ∈ range (s.J + 1 - L), Lower6960.HelperSource.column s A h r c i δ (L + a) : ℕ) : ℤ) = _
    rw [hsum_nat, Nat.cast_mul, Nat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hclip : ((∑ q ∈ Ico j R, (C + j - q * D) : ℕ) : ℤ) =
        ∑ q ∈ Ico j (min R ((C - 1 + j) / D + 1)), ((C : ℤ) + j - (D : ℤ) * q) := by
      have hs : Ico j (min R ((C - 1 + j) / D + 1)) ⊆ Ico j R := fun q hq =>
        mem_Ico.mpr ⟨(mem_Ico.mp hq).1, (mem_Ico.mp hq).2.trans_le (min_le_left _ _)⟩
      have hw (q : ℕ) : q < (C - 1 + j) / D + 1 ↔ q * D < C + j := by
        rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hDpos]; omega
      rw [← sum_subset hs (f := fun q => C + j - q * D) (by
        intro q hq hn
        have hless : ¬ q < (C - 1 + j) / D + 1 := fun h =>
          hn (mem_Ico.mpr ⟨(mem_Ico.mp hq).1, lt_min (mem_Ico.mp hq).2 h⟩)
        exact Nat.sub_eq_zero_of_le (by have := mt (hw q).mpr hless; omega))]
      rw [Nat.cast_sum]
      apply sum_congr rfl
      intro q hq
      have hq' := (hw q).1 ((mem_Ico.mp hq).2.trans_le (min_le_right _ _))
      rw [Nat.cast_sub hq'.le]; push_cast; ring
    rw [hclip, hUmatch j hj]
  have hslots : 2 * (slots s.U ((i + δ) * v) : ℤ) =
      (((s.U - δ * v : ℕ) : ℤ) + 1 - (v : ℤ) * i) * (((s.U - δ * v : ℕ) : ℤ) + 2 - (v : ℤ) * i) := by
    rw [slots, ite_eq_left huv]
    unfold K1_14.triangle
    have heven : 2 ∣ (s.U - (i + δ) * v + 1) * (s.U - (i + δ) * v + 2) := by
      have h := even_iff_two_dvd.mp (Nat.even_mul_succ_self (s.U - (i + δ) * v + 1))
      simpa [Nat.add_assoc] using h
    have hmul := Nat.mul_div_cancel' heven
    have hz := congrArg (fun x : ℕ => (x : ℤ)) hmul
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hz
    have hsub : ((s.U - (i + δ) * v : ℕ) : ℤ) = ((s.U - δ * v : ℕ) : ℤ) - (v : ℤ) * i := by
      rw [Nat.cast_sub huv, Nat.cast_sub hu0]; push_cast; ring
    rw [hz]; push_cast; rw [hsub]; ring
  have hW12 := W12_eval_eq C D L H U hLH hHU (by omega)
  have h24 : (24 * phaseLayer s A h r d c v δ i : ℤ) =
      (2 * (slots s.U ((i + δ) * v) : ℤ)) *
        (12 * (∑ j ∈ Ico L H, ∑ q ∈ Ico j U, ((C : ℤ) + j - (D : ℤ) * q))) := by
    rw [hphase]; ring
  rw [h24, hslots, hW12]
  have hCeq : (C : ℤ) = ((s.m * A - 2 * h * r : ℕ) : ℤ) - 2 * (h : ℤ) * i := by
    dsimp only [C]
    rw [Nat.cast_sub hCi.le, Nat.cast_sub hC0]; push_cast; ring
  have hLeq : (L : ℤ) = ((δ * d : ℕ) : ℤ) + (d : ℤ) * i := by
    dsimp only [L]; push_cast; ring
  have hUeq : (U : ℤ) = (U0 : ℤ) - (uc : ℤ) * i := by
    dsimp only [U]; rw [Nat.cast_sub hUi]; push_cast; ring
  have hHcub : ((H * (H - 1) * (2 * H - 1) : ℕ) : ℤ) = (H : ℤ) * ((H : ℤ) - 1) * (2 * (H : ℤ) - 1) := by
    have h1 : 1 ≤ H := by omega
    have h2 : 1 ≤ 2 * H := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2]; push_cast; ring
  change p5Eval (layerPoly5 (s.U - δ * v) v (s.m * A - 2 * h * r) h D (δ * d) d H U0 uc) (i : ℤ) = _
  unfold layerPoly5
  simp only [p2Mul3_eval, p3Add_eval, p3ScaleN_eval, p3ScaleZ_eval, p3SubConst_eval,
    p2Mul1_eval, p1Mul_eval, p1Add_eval, p1Sub_eval, p1Scale_eval]
  simp only [p1Eval, zNat_val, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  rw [hHcub, hCeq, hLeq, hUeq]
  simp only [zVal, Nat.cast_add, Nat.cast_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

/-! ### 3. Pure-`Nat` Single-Point Fallback (`volN` / `layerN`) -/

def mnA (x y : ℕ) : ℕ := Nat.sub x (Nat.sub x y)

private theorem mnA_eq (x y : ℕ) : mnA x y = min x y := by
  unfold mnA; simp only [Nat.sub_eq]; omega

def volN (stop B J w : ℕ) : ℕ :=
  let last := mnA B (Nat.div (Nat.sub stop 1) w)
  let n := mnA last J
  let l1 := Nat.add last 1
  let len := Nat.sub (mnA l1 J) (Nat.sub (Nat.mul w l1) stop)
  let mom := Nat.mul (Nat.mul n (Nat.add n 1)) (Nat.add n 2)
  let r := Nat.sub last n
  let J1 := Nat.add J 1
  Nat.mul (Nat.sub 1 (Nat.sub 1 stop)) (Nat.add (Nat.add
      (Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul (Nat.mul 3 stop) (Nat.add n 1)) (Nat.add n 2)) mom)
         (Nat.mul (Nat.mul 2 w) mom)) 6)
      (Nat.div (Nat.sub (Nat.mul r (Nat.add (Nat.mul (Nat.mul 2 stop) J1) (Nat.mul J J1)))
         (Nat.mul (Nat.mul (Nat.mul w J1) (Nat.add (Nat.add last n) 1)) r)) 2))
      (Nat.mul (Nat.sub 1 (Nat.sub l1 B)) (Nat.div (Nat.mul len (Nat.add len 1)) 2)))

private theorem volN_eq (stop B J w : ℕ) :
    volN stop B J w = Research6966.HelperWindowPrefix.volume stop B J w := by
  unfold volN Research6966.HelperWindowPrefix.volume
  simp only [mnA_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  by_cases h0 : stop = 0
  · subst h0; simp
  · have h1 : 1 - (1 - stop) = 1 := by omega
    rw [h1, if_neg h0, one_mul]
    generalize min B ((stop - 1) / w) = L
    by_cases hl : L < B
    · have h2 : 1 - (L + 1 - B) = 1 := by omega
      rw [h2, if_pos hl, one_mul]; rfl
    · have h2 : 1 - (L + 1 - B) = 0 := by omega
      rw [h2, if_neg hl, zero_mul]; rfl

def slotsN (U spent : ℕ) : ℕ :=
  cond (Nat.ble spent U)
    (let m := Nat.sub U spent
     Nat.div (Nat.mul (Nat.add m 1) (Nat.add m 2)) 2)
    0

private theorem slotsN_eq (U spent : ℕ) : slotsN U spent = slots U spent := by
  unfold slotsN slots K1_14.triangle
  by_cases h : spent ≤ U
  · simp [Nat.ble_eq_true_of_le h, h, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, nat_div_eq]
  · have hf : Nat.ble spent U = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using h
    simp [hf, h]

def layerN (m B J U A h r d c v δ i : ℕ) : ℕ :=
  let id := Nat.add i δ
  let j := Nat.mul id d
  let used := Nat.mul id c
  let step := Nat.sub 131071 h
  cond (Nat.ble j J && Nat.ble (Nat.add used j) B)
    (Nat.mul (slotsN U (Nat.mul id v))
      (volN (Nat.sub (Nat.sub (Nat.mul m A) (Nat.mul (Nat.mul 2 h) (Nat.add r i)))
        (Nat.mul (Nat.sub step 1) j)) (Nat.sub (Nat.sub B used) j) (Nat.sub J j) step))
    0

private theorem layerN_eq (s : Shape) (A h r d c v δ i : ℕ) :
    layerN s.m s.B s.J s.U A h r d c v δ i =
      Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ i := by
  unfold layerN Research6966.FarSourceArithmetic.fastLayer
  simp only [volN_eq, slotsN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  by_cases h1 : (i + δ) * d ≤ s.J ∧ (i + δ) * c + (i + δ) * d ≤ s.B
  · have hb : (Nat.ble ((i + δ) * d) s.J && Nat.ble ((i + δ) * c + (i + δ) * d) s.B) = true := by
      simp [Nat.ble_eq, h1.1, h1.2]
    rw [hb, ite_eq_left h1]; rfl
  · have hb : (Nat.ble ((i + δ) * d) s.J && Nat.ble ((i + δ) * c + (i + δ) * d) s.B) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases h1a : (i + δ) * d ≤ s.J
      · right; have h1b : ¬ ((i + δ) * c + (i + δ) * d ≤ s.B) := fun x => h1 ⟨h1a, x⟩
        simpa [Bool.eq_false_iff, Nat.ble_eq] using h1b
      · left; simpa [Bool.eq_false_iff, Nat.ble_eq] using h1a
    rw [hb, ite_eq_right h1]; rfl

/-! ### 4. O(#pieces) Piecewise Stepper `sumFast` -/

def checkBasicEnd (m _B J U A h r d _c v δ kLast : ℕ) : Bool :=
  let id := Nat.add kLast δ
  Nat.ble (Nat.mul δ v) U &&
  Nat.ble (Nat.mul id v) U &&
  Nat.ble (Nat.mul id d) J &&
  Nat.blt (Nat.mul (Nat.mul 2 h) (Nat.add r kLast)) (Nat.mul m A)

def sumFast (m B J U A h r d c v δ k1 : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, i =>
    cond (Nat.ble k1 i) 0
      (let D := Nat.sub 131071 h
       let H := Nat.add J 1
       let mA := Nat.mul m A
       let h2 := Nat.mul 2 h
       let C0 := Nat.sub mA (Nat.mul h2 r)
       let Ci := Nat.sub mA (Nat.mul h2 (Nat.add r i))
       let Ri := Nat.sub (Nat.add B 1) (Nat.mul (Nat.add i δ) c)
       let a := Nat.add (Nat.div (Nat.sub Ci 1) D) 1
       let rem := Nat.mod (Nat.sub Ci 1) D
       let Ti := Nat.sub D rem
       let R0 := Nat.sub (Nat.add B 1) (Nat.mul δ c)
       -- Case 1: R(t) <= a(t) and H <= R(t) on [i, kEnd)
       let kEnd1 :=
         cond (Nat.beq c 0)
           (cond (Nat.blt (Nat.mul B D) Ci)
             (mnA k1 (Nat.add i (Nat.add (Nat.div (Nat.sub (Nat.sub Ci (Nat.mul B D)) 1) h2) 1)))
             i)
           (cond (Nat.ble H R0)
             (mnA k1 (Nat.add (Nat.div (Nat.sub R0 H) c) 1))
             i)
       let kLast1 := Nat.sub kEnd1 1
       let RLast1 := Nat.sub (Nat.add B 1) (Nat.mul (Nat.add kLast1 δ) c)
       let CLast1 := Nat.sub mA (Nat.mul h2 (Nat.add r kLast1))
       let ok1 :=
         Nat.blt i kEnd1 &&
         checkBasicEnd m B J U A h r d c v δ kLast1 &&
         Nat.ble (Nat.mul δ c) (Nat.add B 1) &&
         Nat.ble (Nat.mul c kLast1) R0 &&
         Nat.ble H RLast1 &&
         Nat.blt (Nat.mul (Nat.sub Ri 1) D) Ci &&
         Nat.blt (Nat.mul (Nat.sub RLast1 1) D) CLast1
       cond ok1
         (Nat.add
           (sumPoly5Div24 i kEnd1 (layerPoly5 (Nat.sub U (Nat.mul δ v)) v C0 h D (Nat.mul δ d) d H R0 c))
           (sumFast m B J U A h r d c v δ k1 fuel kEnd1))
         (-- Case 2: a(t) = a constant, a <= R(t), H <= a, H <= T(t) on [i, kEnd)
          let jumpA := Nat.add (Nat.div rem h2) 1
          let jumpR := cond (Nat.beq c 0) k1 (Nat.add (Nat.div (Nat.sub Ri a) c) 1)
          let kEnd2 := mnA k1 (Nat.add i (mnA jumpA jumpR))
          let kLast2 := Nat.sub kEnd2 1
          let RLast2 := Nat.sub (Nat.add B 1) (Nat.mul (Nat.add kLast2 δ) c)
          let CLast2 := Nat.sub mA (Nat.mul h2 (Nat.add r kLast2))
          let ok2 :=
            Nat.blt i kEnd2 &&
            checkBasicEnd m B J U A h r d c v δ kLast2 &&
            Nat.blt 0 Ci &&
            Nat.ble H a &&
            Nat.ble a RLast2 &&
            Nat.ble H Ti &&
            Nat.ble (Nat.mul (Nat.sub a 1) D) (Nat.sub CLast2 1)
          cond ok2
            (Nat.add
              (sumPoly5Div24 i kEnd2 (layerPoly5 (Nat.sub U (Nat.mul δ v)) v C0 h D (Nat.mul δ d) d H a 0))
              (sumFast m B J U A h r d c v δ k1 fuel kEnd2))
            (Nat.add (layerN m B J U A h r d c v δ i)
              (sumFast m B J U A h r d c v δ k1 fuel (Nat.add i 1)))))

private theorem phaseLayer_eq_far (s : Shape) (A h r d c v δ i : ℕ) (hJ : s.J < 131071 - h) :
    phaseLayer s A h r d c v δ i = Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ i :=
  (Research6966.FarSourceArithmetic.fastLayer_eq s A h r d c v δ i hJ).symm

private theorem sumFast_eq (s : Shape) (A h r d c v δ k1 : ℕ)
    (hJ : s.J < 131071 - h) :
    ∀ fuel i, k1 - i ≤ fuel →
      sumFast s.m s.B s.J s.U A h r d c v δ k1 fuel i =
        ∑ t ∈ Ico i k1, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t := by
  intro fuel
  induction fuel with
  | zero =>
    intro i hle
    have hki : k1 ≤ i := by omega
    simp [sumFast, Ico_eq_empty_of_le hki]
  | succ fuel ih =>
    intro i hle
    unfold sumFast
    by_cases hki : k1 ≤ i
    · have hb : Nat.ble k1 i = true := Nat.ble_eq_true_of_le hki
      simp only [hb, Bool.cond_true, Ico_eq_empty_of_le hki, sum_empty]
    · have hb : Nat.ble k1 i = false := by simpa [Bool.eq_false_iff, Nat.ble_eq] using hki
      simp only [hb, Bool.cond_false]
      set D := Nat.sub 131071 h
      set H := Nat.add s.J 1
      set mA := Nat.mul s.m A
      set h2 := Nat.mul 2 h
      set C0 := Nat.sub mA (Nat.mul h2 r)
      set Ci := Nat.sub mA (Nat.mul h2 (Nat.add r i))
      set Ri := Nat.sub (Nat.add s.B 1) (Nat.mul (Nat.add i δ) c)
      set a := Nat.add (Nat.div (Nat.sub Ci 1) D) 1
      set rem := Nat.mod (Nat.sub Ci 1) D
      set Ti := Nat.sub D rem
      set R0 := Nat.sub (Nat.add s.B 1) (Nat.mul δ c)
      set kEnd1 := cond (Nat.beq c 0)
        (cond (Nat.blt (Nat.mul s.B D) Ci)
          (mnA k1 (Nat.add i (Nat.add (Nat.div (Nat.sub (Nat.sub Ci (Nat.mul s.B D)) 1) h2) 1)))
          i)
        (cond (Nat.ble H R0) (mnA k1 (Nat.add (Nat.div (Nat.sub R0 H) c) 1)) i)
      set kLast1 := Nat.sub kEnd1 1
      set RLast1 := Nat.sub (Nat.add s.B 1) (Nat.mul (Nat.add kLast1 δ) c)
      set CLast1 := Nat.sub mA (Nat.mul h2 (Nat.add r kLast1))
      set ok1 :=
        Nat.blt i kEnd1 &&
        checkBasicEnd s.m s.B s.J s.U A h r d c v δ kLast1 &&
        Nat.ble (Nat.mul δ c) (Nat.add s.B 1) &&
        Nat.ble (Nat.mul c kLast1) R0 &&
        Nat.ble H RLast1 &&
        Nat.blt (Nat.mul (Nat.sub Ri 1) D) Ci &&
        Nat.blt (Nat.mul (Nat.sub RLast1 1) D) CLast1
      have hDpos : 0 < 131071 - h := by omega
      by_cases hok1 : ok1 = true
      · rw [hok1]; simp only [Bool.cond_true]
        have hk1_le : kEnd1 ≤ k1 := by
          dsimp only [kEnd1]
          cases Nat.beq c 0 <;> simp only [Bool.cond_true, Bool.cond_false]
          · cases Nat.ble H R0 <;> simp only [Bool.cond_true, Bool.cond_false, mnA_eq]
            · omega
            · exact min_le_left _ _
          · cases Nat.blt (Nat.mul s.B D) Ci <;> simp only [Bool.cond_true, Bool.cond_false, mnA_eq]
            · omega
            · exact min_le_left _ _
        simp only [ok1, checkBasicEnd, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
          Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at hok1
        obtain ⟨⟨⟨⟨⟨⟨hik, ⟨⟨⟨hdu, huv⟩, hjd⟩, hCiL⟩⟩, hdcB⟩, hckR⟩, hHRL⟩, hRiC⟩, hRLC⟩ := hok1
        have hstep : k1 - kEnd1 ≤ fuel := by omega
        rw [Nat.add_eq, ih kEnd1 hstep]
        have hsplit : ∑ t ∈ Ico i k1, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t =
            (∑ t ∈ Ico i kEnd1, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t) +
            (∑ t ∈ Ico kEnd1 k1, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t) := by
          rw [sum_Ico_consecutive _ hik.le hk1_le]
        rw [hsplit]; congr 1
        apply sumPoly5Div24_eq i kEnd1 hik.le
        rw [Nat.cast_sum, mul_sum]
        apply sum_congr rfl
        intro t ht
        have hkLast1 : kLast1 = kEnd1 - 1 := rfl
        have hHdef : H = s.J + 1 := rfl
        have hti : i ≤ t := (mem_Ico.mp ht).1
        have htL : t ≤ kLast1 := by have := (mem_Ico.mp ht).2; omega
        rw [← phaseLayer_eq_far s A h r d c v δ t hJ]
        have hRt : s.B + 1 - (t + δ) * c = R0 - c * t := by
          have : (t + δ) * c = δ * c + c * t := by ring
          simp only [R0, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]; omega
        have hctR : c * t ≤ R0 := (Nat.mul_le_mul_left c htL).trans hckR
        have hHRt : s.J + 1 ≤ R0 - c * t := by
          have h1 : RLast1 = R0 - c * kLast1 := by
            dsimp only [RLast1, R0]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
            have : (kLast1 + δ) * c = δ * c + c * kLast1 := by ring
            omega
          rw [h1] at hHRL
          have : c * t ≤ c * kLast1 := Nat.mul_le_mul_left c htL
          omega
        have hCt : 2 * h * (r + t) < s.m * A := by
          have : 2 * h * (r + t) ≤ 2 * h * (r + kLast1) := Nat.mul_le_mul_left (2 * h) (by omega)
          exact lt_of_le_of_lt this hCiL
        have hC0 : 2 * h * r ≤ s.m * A := by
          have : 2 * h * r ≤ 2 * h * (r + kLast1) := Nat.mul_le_mul_left (2 * h) (by omega)
          omega
        have huvt : (t + δ) * v ≤ s.U :=
          (Nat.mul_le_mul_right v (by omega : t + δ ≤ kLast1 + δ)).trans huv
        have hLHt : (t + δ) * d ≤ s.J + 1 :=
          ((Nat.mul_le_mul_right d (by omega : t + δ ≤ kLast1 + δ)).trans hjd).trans (Nat.le_succ _)
        have hRltC : (s.B + 1 - (t + δ) * c - 1) * (131071 - h) < s.m * A - 2 * h * (r + t) := by
          -- Linear interpolation between i and kLast1!
          have h1 : 1 ≤ s.B + 1 - (t + δ) * c := by rw [hRt]; omega
          have h2 : 1 ≤ Ri := by
            have : Ri = R0 - c * i := by
              dsimp only [Ri, R0]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
              have : (i + δ) * c = δ * c + c * i := by ring
              omega
            rw [this]; have : c * i ≤ c * t := Nat.mul_le_mul_left c hti; omega
          have h3 : 1 ≤ RLast1 := by omega
          have hRi_eq : Ri = R0 - c * i := by
            dsimp only [Ri, R0]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
            have : (i + δ) * c = δ * c + c * i := by ring
            omega
          have hRL_eq : RLast1 = R0 - c * kLast1 := by
            dsimp only [RLast1, R0]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
            have : (kLast1 + δ) * c = δ * c + c * kLast1 := by ring
            omega
          have hCi_le : 2 * h * (r + i) ≤ s.m * A := by
            have : 2 * h * (r + i) ≤ 2 * h * (r + kLast1) := Nat.mul_le_mul_left (2 * h) (by omega)
            omega
          -- (R0 - 1 - c*t)*D < mA - 2*h*(r+t) holds at i and kLast1, and i <= t <= kLast1!
          -- In Z, f(t) = (mA - 2*h*(r+t)) - (R0 - 1 - c*t)*D is affine in t, positive at i and kLast1!
          have hci : c * i ≤ R0 := (Nat.mul_le_mul_left c (hti.trans htL)).trans hckR
          have hR0pos : 1 ≤ R0 := by omega
          have hstep_i : (R0 - c * i - 1) * (131071 - h) < s.m * A - 2 * h * (r + i) := by
            rw [← hRi_eq]; exact hRiC
          have hstep_L : (R0 - c * kLast1 - 1) * (131071 - h) < s.m * A - 2 * h * (r + kLast1) := by
            rw [← hRL_eq]; exact hRLC
          rw [hRt]
          have hdi : 1 ≤ R0 - c * i := by rw [← hRi_eq]; exact h2
          have hdL : 1 ≤ R0 - c * kLast1 := by rw [← hRL_eq]; exact h3
          have hdt : 1 ≤ R0 - c * t := by rw [← hRt]; exact h1
          have hz1 : ((R0 - c * i - 1 : ℕ) : ℤ) * (131071 - h : ℕ) < (s.m * A - 2 * h * (r + i) : ℕ) := by
            exact_mod_cast hstep_i
          have hz2 : ((R0 - c * kLast1 - 1 : ℕ) : ℤ) * (131071 - h : ℕ) < (s.m * A - 2 * h * (r + kLast1) : ℕ) := by
            exact_mod_cast hstep_L
          have h1 : 1 ≤ ((131071 - h : ℕ) : ℤ) := by exact_mod_cast hDpos
          have hstep1 : 0 ≤ (t - i : ℤ) := by omega
          have hstep2 : 0 ≤ (kLast1 - t : ℤ) := by omega
          by_cases heq : kLast1 = i
          · have hti' : t = i := by omega
            subst hti'; exact hstep_i
          · have hpos : (0 : ℤ) < (kLast1 : ℤ) - (i : ℤ) := by omega
            zify [hdi, hdL, hdt, hci, hckR, hctR, hCi_le, hCiL.le, hCt.le] at hz1 hz2 ⊢
            have h1' : 0 < ((s.m * A : ℤ) - 2 * h * (r + i) - ((R0 : ℤ) - c * i - 1) * ((131071 - h : ℕ) : ℤ)) := by linarith
            have h2' : 0 < ((s.m * A : ℤ) - 2 * h * (r + kLast1) - ((R0 : ℤ) - c * kLast1 - 1) * ((131071 - h : ℕ) : ℤ)) := by linarith
            have hcomb : 0 < ((kLast1 : ℤ) - t) * ((s.m * A : ℤ) - 2 * h * (r + i) - ((R0 : ℤ) - c * i - 1) * ((131071 - h : ℕ) : ℤ)) +
                ((t : ℤ) - i) * ((s.m * A : ℤ) - 2 * h * (r + kLast1) - ((R0 : ℤ) - c * kLast1 - 1) * ((131071 - h : ℕ) : ℤ)) := by
              nlinarith
            have hid : ((kLast1 : ℤ) - t) * ((s.m * A : ℤ) - 2 * h * (r + i) - ((R0 : ℤ) - c * i - 1) * ((131071 - h : ℕ) : ℤ)) +
                ((t : ℤ) - i) * ((s.m * A : ℤ) - 2 * h * (r + kLast1) - ((R0 : ℤ) - c * kLast1 - 1) * ((131071 - h : ℕ) : ℤ)) =
                ((kLast1 : ℤ) - i) * ((s.m * A : ℤ) - 2 * h * (r + t) - ((R0 : ℤ) - c * t - 1) * ((131071 - h : ℕ) : ℤ)) := by ring
            rw [hid] at hcomb
            nlinarith
        symm
        apply layerPoly5_eval_eq s A h r d c v δ R0 c t hdu huvt hC0 hCt hJ hLHt hctR hHRt
        intro j _
        rw [hRt]
        apply min_eq_left
        have hdiv : R0 - c * t - 1 ≤ (s.m * A - 2 * h * (r + t) - 1 + j) / (131071 - h) := by
          rw [Nat.le_div_iff_mul_le hDpos]
          rw [hRt] at hRltC
          omega
        omega
      · have hok1f : ok1 = false := Bool.eq_false_iff.mpr hok1
        rw [hok1f]; simp only [Bool.cond_false]
        set jumpA := Nat.add (Nat.div rem h2) 1
        set jumpR := cond (Nat.beq c 0) k1 (Nat.add (Nat.div (Nat.sub Ri a) c) 1)
        set kEnd2 := mnA k1 (Nat.add i (mnA jumpA jumpR))
        set kLast2 := Nat.sub kEnd2 1
        set RLast2 := Nat.sub (Nat.add s.B 1) (Nat.mul (Nat.add kLast2 δ) c)
        set CLast2 := Nat.sub mA (Nat.mul h2 (Nat.add r kLast2))
        set ok2 :=
          Nat.blt i kEnd2 &&
          checkBasicEnd s.m s.B s.J s.U A h r d c v δ kLast2 &&
          Nat.blt 0 Ci &&
          Nat.ble H a &&
          Nat.ble a RLast2 &&
          Nat.ble H Ti &&
          Nat.ble (Nat.mul (Nat.sub a 1) D) (Nat.sub CLast2 1)
        by_cases hok2 : ok2 = true
        · rw [hok2]; simp only [Bool.cond_true]
          have hk2_le : kEnd2 ≤ k1 := by dsimp only [kEnd2]; rw [mnA_eq]; exact min_le_left _ _
          simp only [ok2, checkBasicEnd, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
            Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at hok2
          obtain ⟨⟨⟨⟨⟨⟨hik, ⟨⟨⟨hdu, huv⟩, hjd⟩, hCiL⟩⟩, hCipos⟩, hHa⟩, haRL⟩, hHTi⟩, haCL⟩ := hok2
          have hstep : k1 - kEnd2 ≤ fuel := by omega
          rw [Nat.add_eq, ih kEnd2 hstep]
          have hsplit : ∑ t ∈ Ico i k1, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t =
              (∑ t ∈ Ico i kEnd2, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t) +
              (∑ t ∈ Ico kEnd2 k1, Research6966.FarSourceArithmetic.fastLayer s A h r d c v δ t) := by
            rw [sum_Ico_consecutive _ hik.le hk2_le]
          rw [hsplit]; congr 1
          apply sumPoly5Div24_eq i kEnd2 hik.le
          rw [Nat.cast_sum, mul_sum]
          apply sum_congr rfl
          intro t ht
          have hkLast2 : kLast2 = kEnd2 - 1 := rfl
          have hHdef : H = s.J + 1 := rfl
          have hremdef : rem = (Ci - 1) % (131071 - h) := rfl
          have hadef : a = (Ci - 1) / (131071 - h) + 1 := rfl
          have hti : i ≤ t := (mem_Ico.mp ht).1
          have htL : t ≤ kLast2 := by have := (mem_Ico.mp ht).2; omega
          rw [← phaseLayer_eq_far s A h r d c v δ t hJ]
          have hCt : 2 * h * (r + t) < s.m * A := by
            have : 2 * h * (r + t) ≤ 2 * h * (r + kLast2) := Nat.mul_le_mul_left (2 * h) (by omega)
            exact lt_of_le_of_lt this hCiL
          have hC0 : 2 * h * r ≤ s.m * A := by
            have : 2 * h * r ≤ 2 * h * (r + kLast2) := Nat.mul_le_mul_left (2 * h) (by omega)
            omega
          have huvt : (t + δ) * v ≤ s.U :=
            (Nat.mul_le_mul_right v (by omega : t + δ ≤ kLast2 + δ)).trans huv
          have hLHt : (t + δ) * d ≤ s.J + 1 :=
            ((Nat.mul_le_mul_right d (by omega : t + δ ≤ kLast2 + δ)).trans hjd).trans (Nat.le_succ _)
          symm
          apply layerPoly5_eval_eq s A h r d c v δ a 0 t hdu huvt hC0 hCt hJ hLHt (by simp) (by simp only [Nat.zero_mul, Nat.sub_zero]; omega)
          intro j hj
          simp only [Nat.zero_mul, Nat.sub_zero]
          have hjH : j < s.J + 1 := (mem_Ico.mp hj).2
          have hRt : a ≤ s.B + 1 - (t + δ) * c := by
            have : (t + δ) * c ≤ (kLast2 + δ) * c := Nat.mul_le_mul_right c (by omega)
            dsimp only [RLast2] at haRL; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] at haRL
            omega
          -- Show (C(t) - 1 + j) / D + 1 = a!
          have hCmono1 : s.m * A - 2 * h * (r + t) ≤ Ci := by
            dsimp only [Ci, mA, h2]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
            have : 2 * h * (r + i) ≤ 2 * h * (r + t) := Nat.mul_le_mul_left (2 * h) (by omega)
            omega
          have hCmono2 : CLast2 ≤ s.m * A - 2 * h * (r + t) := by
            dsimp only [CLast2, mA, h2]; simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
            have : 2 * h * (r + t) ≤ 2 * h * (r + kLast2) := Nat.mul_le_mul_left (2 * h) (by omega)
            omega
          have hdiv_eq : (s.m * A - 2 * h * (r + t) - 1 + j) / (131071 - h) = a - 1 := by
            have hlo : (a - 1) * (131071 - h) ≤ s.m * A - 2 * h * (r + t) - 1 + j := by
              have h1 : (a - 1) * (131071 - h) ≤ CLast2 - 1 := haCL
              omega
            have hhi : s.m * A - 2 * h * (r + t) - 1 + j < a * (131071 - h) := by
              have hmod : (Ci - 1) % (131071 - h) + (131071 - h) * ((Ci - 1) / (131071 - h)) = Ci - 1 :=
                Nat.mod_add_div (Ci - 1) (131071 - h)
              have hrem_lt : rem < 131071 - h := Nat.mod_lt _ hDpos
              have ha_eq : a = (Ci - 1) / (131071 - h) + 1 := rfl
              have hjTi : j < 131071 - h - rem := by
                dsimp only [Ti, D, H] at hHTi; simp only [Nat.add_eq, Nat.sub_eq] at hHTi; omega
              have hmul : a * (131071 - h) = (131071 - h) * ((Ci - 1) / (131071 - h)) + (131071 - h) := by
                rw [ha_eq, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
              omega
            apply Nat.le_antisymm
            · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hDpos).2 (by
                have : (a - 1 + 1) * (131071 - h) = a * (131071 - h) := by
                  have : 1 ≤ a := by omega
                  rw [Nat.sub_add_cancel this]
                rw [this]; exact hhi))
            · exact (Nat.le_div_iff_mul_le hDpos).2 hlo
          rw [hdiv_eq]
          have hapos : 1 ≤ a := by omega
          rw [Nat.sub_add_cancel hapos]
          exact min_eq_right hRt
        · have hok2f : ok2 = false := Bool.eq_false_iff.mpr hok2
          rw [hok2f]; simp only [Bool.cond_false]
          have hstep : k1 - (i + 1) ≤ fuel := by omega
          rw [Nat.add_eq, Nat.add_eq, layerN_eq, ih (i + 1) hstep]
          have hlt : i < k1 := by omega
          rw [sum_eq_sum_Ico_succ_bot hlt]

def fastPhaseNat (s : Shape) (A h r d c v δ : ℕ) : ℕ :=
  let n := Nat.add (Nat.div s.J d) 1
  sumFast s.m s.B s.J s.U A h r d c v δ n n 0

theorem far_fastPhase_eq (s : Shape) (A h r d c v δ : ℕ) (hJ : s.J < 131071 - h) :
    Research6966.FarSourceArithmetic.fastPhase s A h r d c v δ = fastPhaseNat s A h r d c v δ := by
  unfold Research6966.FarSourceArithmetic.fastPhase fastPhaseNat
  rw [Research6966.HelperWindowGrouping.sumCount_eq]
  rw [sumFast_eq s A h r d c v δ (Nat.add (Nat.div s.J d) 1) hJ _ 0 (by simp)]
  simp [Nat.Ico_zero_eq_range, Nat.add_eq, nat_div_eq]

theorem rescue_fastPhase_eq (s : Shape) (A h r d c v δ : ℕ)
    (hJ : s.J < 131071 - h) (hC : 2 * h * (r + s.J / d) < s.m * A) :
    Lower6960.RescueSource.fastPhase s A h r d c v δ = fastPhaseNat s A h r d c v δ := by
  rw [Lower6960.RescueSource.fastPhase_eq s A h r d c v δ hJ hC,
    ← Research6966.FarSourceArithmetic.fastPhase_eq s A h r d c v δ hJ,
    far_fastPhase_eq s A h r d c v δ hJ]

def fastValue (q : Research6966.FarSourceArithmetic.Request) (A h : ℕ) : ℤ :=
  ((fastPhaseNat q.bank.shape A h q.reserve q.slope q.excess q.seed 0 -
    fastPhaseNat q.bank.shape A h q.reserve q.slope q.excess q.seed 1 : ℕ) : ℤ) -
    (P1_7.debit h q.bank : ℤ)

theorem far_value_eq (q : Research6966.FarSourceArithmetic.Request) (A h : ℕ)
    (hJ : q.bank.shape.J < 131071 - h) :
    ((Research6966.FarSourceArithmetic.fastPhase q.bank.shape A h q.reserve q.slope q.excess q.seed 0 -
      Research6966.FarSourceArithmetic.fastPhase q.bank.shape A h q.reserve q.slope q.excess q.seed 1 : ℕ) : ℤ) -
      (P1_7.debit h q.bank : ℤ) = fastValue q A h := by
  unfold fastValue
  rw [far_fastPhase_eq _ _ _ _ _ _ _ 0 hJ, far_fastPhase_eq _ _ _ _ _ _ _ 1 hJ]

end Opt6972MidPhase

end
