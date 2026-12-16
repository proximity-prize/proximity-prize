import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNativeBudgets6407
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407

-- Source unit FourthTwinEnd47.lean
section UnitOfFourthTwinEnd47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
namespace Twin
variable {S : KerD45Syzygy D} (f : Twin S) {F : Type*} [Field F] [CharP F 2] [IsAlgClosed F]
include f

theorem endContradiction (i : K →+* F) (small : (tags47 D).card≤120000)
    (nz : f.C0.derivative≠0)
    (hk : C f.γ*f.H=loc (off S)^2*delta S*f.K0)
    (kc : f.Δ*f.C0*f.K0=C f.γ*D.gj 2*loc (low D)*f.B*f.C0.derivative)
    (wz : f.Δ*f.C0*f.W=C f.γ*D.gj 2*loc (low D)*loc (off S)*f.Z0*f.C0.derivative) :
    False := by
  apply f.endDeg nz hk wz
  let s := ((delta S).map i).roots.toFinset ∪ ((loc (off S)).map i).roots.toFinset
  have h := Finset.sum_le_sum (s:=s) (fun x _ => f.endLocal i x nz hk kc)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  rw [vFull i (delta S) s Finset.subset_union_left,
      vFull i (loc (off S)) s Finset.subset_union_right] at h
  have ms : (∑ x ∈ s, (if x∈marked47 i D then 1 else 0 : ℤ)) ≤ 120000 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have ss : (s.filter fun x => x∈marked47 i D) ⊆ marked47 i D := fun _ hx => (Finset.mem_filter.mp hx).2
    exact Int.ofNat_le.mpr ((Finset.card_le_card ss).trans (marked_card i small))
  have a := vSum i f.Z0 s
  have b := vSum i f.E s
  have l := vSum i (loc (low D)) s
  have c := vSum i f.C0.derivative s
  omega
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTwinEnd47

-- Source unit FourthFixP047.lean
section UnitOfFourthFixP047
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



open B6407NativeLabelAssembly
theorem tags_small {u₀ u₁ : I→ K} {q : ℕ} {f : B6402HardFactor.Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (cap : ∀ i,d.D.k i≤3) (charge : B6407LabelAlphabet.charge f < 187257) :
    (tags47 d.D).card ≤ 187256 := by
  have sub : tags47 d.D ⊆ B6407LabelAlphabet.exceptions f ∪ B6407LabelAlphabet.forced f := by
    intro i hi
    obtain ⟨hb,ha⟩ := (Finset.mem_filter.mp hi).2
    have hc := cap i
    by_cases h : d.D.k i=2
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
      exact (d.slopeFibre i).mp ((slope_fibre_zero_iff_of_positive (D:=d.D) i (by omega)
        (by omega)).mpr ⟨ha,native_middle_root_of_high_site (D:=d.D) i hb⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [←d.orders];omega⟩)
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  unfold B6407LabelAlphabet.charge at charge
  omega

theorem middle_zero_op (D : KerD45Data) (κ : K[X]) (mid : D.gj 1=0)
    (sh : cost D + 2*(D.n0+D.n1)<471100)
    (mh : hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd : κ.natDegree≤0) :
    op (D.gj 2) κ (Ndom*D.gj 0) = 0 := by
  by_contra hn
  let T := nativeHighSites D
  have dv (i : I) (hi : i∈T) : (X-C (BinaryIRSProfile.domain i))^4 ∣
      op (D.gj 2) κ (Ndom*D.gj 0) := by
    have d : 2≤ D.k i := (Finset.mem_filter.mp hi).2
    have h := op_local_dvd (D.gj 2) (D.gj 1) (D.gj 0) 1 (C (D.y i)) Ndom κ mh
      (by simp) (BinaryIRSProfile.domain i) (D.y i) (locator_root i) (by simp)
      (by simp [mid]) ((pow_dvd_pow _ (by omega : 3≤2*D.k i-1)).trans (recv47 D i))
    simpa [mid] using h
  have low := sum_ord_le_natDegree_of_dvd T BinaryIRSProfile.domain
    BinaryIRSProfile.domain.injective _ hn (fun _ => 4) dv
  simp only [Finset.sum_const,smul_eq_mul,T,nativeHighSites_card] at low
  have ub := op_degree (D.gj 2) κ (Ndom*D.gj 0) (cost D) (2097152+(D.gj 0).natDegree)
    (degABC D).1 kd (by exact natDegree_mul_le.trans (by rw [locator_degree]))
  have c := (degABC D).2.2
  have card := D.n_sum_eq_N
  have few := D.n3_2nt_le
  norm_num [wY,N] at c card few
  unfold cost at *
  norm_num [wY] at *
  omega

theorem middle_zero_opSite (S : KerD45Syzygy D) (κ : K[X]) (mid : D.gj 1=0)
    (sh : cost D + 2*(D.n0+D.n1)<471100)
    (mh : hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd : κ.natDegree≤0) :
    OpSite S κ = 0 := by
  unfold OpSite
  rw [mid,zero_mul,zero_add,←mul_assoc,mul_comm (Ndom*D.gj 0),
    op_mul_flat _ _ _ _ (derivative_square _) (by rw [hasse2_square,derivative_comp_square];simp),
    middle_zero_op D κ mid sh mh kd,mul_zero]

theorem op_zero_p0 (S : KerD45Syzygy D) (p0 : S.P0=0) (κ : K[X])
    (sh : 1000*cost D+1310*(D.n0+D.n1) ≤ 301115000+1195*D.n3)
    (plane : cost D + 2*(D.n0+D.n1)<471100) (small : 2097163+11*D.n3 ≤ 7*cost D+8*(D.n0+D.n1) → 23500*(tags47 D).card + 925400*cost D + 1208000*(D.n0+D.n1) ≤ 278850000000+1135000*D.n3)
    (mh : hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd : κ.natDegree≤0) :
    OpSite S κ = 0 := by
  by_cases mid : D.gj 1=0
  · exact middle_zero_opSite S κ mid plane mh kd
  obtain ⟨p,q,r,qn,p2,q2,r2⟩ := native_wronskian_square_roots mid plane
  by_contra h
  obtain ⟨f⟩ := frame47 S p q r κ p0 p2 q2 r2 sh mh kd h
  have fn : f.q ≠ 0 := by
    intro z
    apply native_middle_wronskian_nonzero mid plane
    rw [←f.q2,z,zero_pow (by decide)]
  obtain ⟨a⟩ := f.panel_nonzero mid fn
  apply a.noPanel (algebraMap K (AlgebraicClosure K))
  apply small
  have xs:=f.cap.syz
  have high:=f.cap.high
  have raw:=f.cap.raw
  rw [loc_deg,low_card] at xs raw
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthFixP047
