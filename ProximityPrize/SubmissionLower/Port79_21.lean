import ProximityPrize.SubmissionLower.Port79_21Loss
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Koala6979.Part21
noncomputable section

open Polynomial Finset
open K1 (K I node)
open K1_13 (Geom Row embed extend jet atJet shiftJet OrderAt)
open K1_13_2 (SourceExponent Local topWeight toRow)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open scoped BigOperators
variable {w:I → K} {Γ:Finset K} {s:K → Polynomial K}

section TaylorRanks
private theorem geom_smul (c:Geom) (P:Row 4) :
    c • P = MvPolynomial.C (Polynomial.C c) * P:=by
  ext m
  simp [MvPolynomial.coeff_C_mul,Polynomial.smul_eq_C_mul]


/- Filter the degree-n symbol by *monomial*, retaining the entire vector
of polynomials at all marks as a single block. -/
private def block (Γ:Finset K) (s:K → Polynomial K) (m:JetExp) :
    Row 4 →ₗ[Geom] (↥Γ → Polynomial Geom) where
  toFun P γ:= (shiftJet P (extend (s γ.val))).coeff m
  map_add' P Q:=by
    funext γ
    simp [shiftJet,MvPolynomial.eval₂_add]
  map_smul' c P:=by
    funext γ
    simp only [RingHom.id_apply,Pi.smul_apply,geom_smul,shiftJet,
      MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,MvPolynomial.coeff_C_mul,
      Polynomial.smul_eq_C_mul]

private theorem grade_finite (n:ℕ): {m:JetExp | m.degree = n}.Finite:=
  Finsupp.finite_of_degree_eq n

private def grade (n:ℕ):Finset JetExp:=
  (grade_finite n).toFinset

private theorem in_grade {n:ℕ} {m:JetExp}:m ∈ grade n ↔ m.degree = n:=
  (grade_finite n).mem_toFinset

private def before (T:Finset JetExp) (m:JetExp):Finset JetExp:=
  T.filter (fun u => toLex u < toLex m)

private def cut (Γ:Finset K) (s:K → Polynomial K) (n:ℕ) (T:Finset JetExp) :
    Submodule Geom (Row 4) where
  carrier:= {P | P ∈ pointLayer Γ s n ∧ ∀ m ∈ T,block Γ s m P = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => map_zero _⟩
  add_mem' :=by
    intro P Q hP hQ
    refine ⟨Submodule.add_mem _ hP.1 hQ.1,fun m hm => ?_⟩
    rw [map_add,hP.2 m hm,hQ.2 m hm,add_zero]
  smul_mem' :=by
    intro c P hP
    refine ⟨Submodule.smul_mem _ c hP.1,fun m hm => ?_⟩
    rw [map_smul,hP.2 m hm,smul_zero]

private instance cutFinite (Γ:Finset K) (s:K → Polynomial K) (n:ℕ) (T:Finset JetExp) :
    Module.Finite Geom (cut Γ s n T):=by
  have hs:cut Γ s n T ≤ pointLayer Γ s n:=fun _ h => h.1
  have:IsNoetherian Geom (pointLayer Γ s n):=isNoetherian_of_isNoetherianRing_of_finite Geom (pointLayer Γ s n)
  exact Module.Finite.of_injective (Submodule.inclusion hs) (Submodule.inclusion_injective hs)

private def testBlock (Γ:Finset K) (s:K → Polynomial K) (n:ℕ)
    (T:Finset JetExp) (m:JetExp):=
  (block Γ s m).domRestrict (cut Γ s n T)

private theorem cut_step (Γ:Finset K) (s:K → Polynomial K) (n:ℕ)
    (T:Finset JetExp) (m:JetExp) :
    Module.finrank Geom (testBlock Γ s n T m).range +
      Module.finrank Geom (cut Γ s n (insert m T)) = Module.finrank Geom (cut Γ s n T):=by
  let f:=testBlock Γ s n T m
  have hm (P:f.ker):P.val.val ∈ cut Γ s n (insert m T):=by
    refine ⟨P.val.property.1,?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact LinearMap.mem_ker.mp P.property
    · exact P.val.property.2 u hu
  let g:= ((cut Γ s n T).subtype.comp f.ker.subtype).codRestrict (cut Γ s n (insert m T)) hm
  have hg:Function.Bijective g:=by
    constructor
    · intro P Q h
      exact Subtype.ext (Subtype.ext (congrArg (fun R:cut Γ s n (insert m T) => R.val) h))
    · intro P
      let Q:cut Γ s n T:=
        ⟨P.val,P.property.1,fun u hu => P.property.2 u (Finset.mem_insert_of_mem hu)⟩
      have hQ:Q ∈ f.ker:=LinearMap.mem_ker.mpr (P.property.2 m (Finset.mem_insert_self _ _))
      exact ⟨⟨Q,hQ⟩,Subtype.ext rfl⟩
  have eq:= (LinearEquiv.ofBijective g hg).finrank_eq
  have dim:=LinearMap.finrank_range_add_finrank_ker (K:=Geom)
    (V:= ↥(cut Γ s n T)) (V₂:= ↥Γ → Polynomial Geom) f
  exact (congrArg (Nat.add (Module.finrank Geom f.range)) eq.symm).trans dim

private theorem cut_sum (Γ:Finset K) (s:K → Polynomial K) (n:ℕ) (T:Finset JetExp) :
    (∑ m ∈ T,Module.finrank Geom (testBlock Γ s n (before T m) m).range) +
      Module.finrank Geom (cut Γ s n T) = pointDim Γ s n:=by
  classical
  have base:cut Γ s n ∅ = pointLayer Γ s n:=by
    ext P
    change (P ∈ pointLayer Γ s n ∧ ∀ m ∈ (∅ :Finset JetExp),block Γ s m P = 0) ↔ _
    simp
  suffices aux: ∀ k,∀ A:Finset JetExp,A.card ≤ k →
      (∑ m ∈ A,Module.finrank Geom (testBlock Γ s n (before A m) m).range) +
        Module.finrank Geom (cut Γ s n A) = pointDim Γ s n from aux T.card T le_rfl
  intro k
  induction k with
  | zero =>
    intro A ha
    have he:A = ∅ :=Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ha)
    rw [he,base,Finset.sum_empty,zero_add,pointDim]
  | succ k ih =>
    intro A ha
    by_cases ne:A.Nonempty
    · obtain ⟨m,hm,hmax⟩:=Finset.exists_max_image A (fun u => toLex u) ne
      let B:=A.erase m
      have hcard:B.card ≤ k:=by
        dsimp only [B]
        rw [Finset.card_erase_of_mem hm]
        omega
      have htop:before A m = B:=by
        ext u
        simp only [before,B,Finset.mem_filter,Finset.mem_erase]
        exact ⟨fun h => ⟨fun he => h.2.ne (congrArg toLex he),h.1⟩,
          fun h => ⟨h.2,lt_of_le_of_ne (hmax u h.2) (fun e => h.1 (toLex.injective e))⟩⟩
      have hsame (u:JetExp) (hu:u ∈ B):before A u = before B u:=by
        ext v
        simp only [before,B,Finset.mem_filter,Finset.mem_erase]
        refine ⟨fun h => ⟨⟨?_,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
        intro he
        subst v
        exact not_lt_of_ge (hmax u (Finset.mem_erase.mp hu).2) h.2
      have hsum: (∑ u ∈ A,Module.finrank Geom (testBlock Γ s n (before A u) u).range) =
          Module.finrank Geom (testBlock Γ s n B m).range +
          ∑ u ∈ B,Module.finrank Geom (testBlock Γ s n (before B u) u).range:=by
        rw [← Finset.add_sum_erase _ _ hm,htop]
        apply congrArg (fun z:ℕ => Module.finrank Geom (testBlock Γ s n B m).range + z)
        exact Finset.sum_congr rfl fun u hu => by rw [hsame u hu]
      have hstep:=cut_step Γ s n B m
      rw [show insert m B = A from Finset.insert_erase hm] at hstep
      rw [hsum,Nat.add_comm (Module.finrank Geom (testBlock Γ s n B m).range),
        Nat.add_assoc,hstep]
      exact ih B hcard
    · have he:A = ∅ :=Finset.not_nonempty_iff_eq_empty.mp ne
      rw [he,base,Finset.sum_empty,zero_add,pointDim]

private theorem cut_grade (Γ:Finset K) (s:K → Polynomial K) (n:ℕ) :
    cut Γ s n (grade n) = pointLayer Γ s (n+1):=by
  apply le_antisymm
  · intro P hp
    refine ⟨hp.1.1,hp.1.2.1,?_⟩
    intro γ hγ m hm
    have h:n ≤ m.degree:=hp.1.2.2 γ hγ m hm
    change n + 1 ≤ m.degree
    by_contra! hlt
    have hz:=hp.2 m (in_grade.mpr (by omega))
    exact (MvPolynomial.mem_support_iff.mp hm) (congrFun hz ⟨γ,hγ⟩)
  · intro P hp
    refine ⟨point_antitone Γ s (Nat.le_succ n) hp,?_⟩
    intro m hm
    funext γ
    change (shiftJet P (extend (s γ.val))).coeff m = 0
    apply MvPolynomial.notMem_support_iff.mp
    intro hmem
    have h:n+1 ≤ m.degree:=hp.2.2 γ.val γ.property m hmem
    have:=in_grade.mp hm
    omega

private def pivot (Γ:Finset K) (s:K → Polynomial K) (n:ℕ) (m:JetExp):ℕ:=
  Module.finrank Geom (testBlock Γ s n (before (grade n) m) m).range

private theorem loss_eq (Γ:Finset K) (s:K → Polynomial K) (n:ℕ) :
    pointDim Γ s n - pointDim Γ s (n+1) = ∑ m ∈ grade n,pivot Γ s n m:=by
  have h:=cut_sum Γ s n (grade n)
  rw [cut_grade] at h
  change (∑ m ∈ grade n,pivot Γ s n m) + pointDim Γ s (n+1) = pointDim Γ s n at h
  omega

private def shiftMap (S:Polynomial Geom):Row 4 →+* Row 4:=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (jet S i))

private theorem shift_partial (S:Polynomial Geom) (i:Fin 4) (P:Row 4) :
    shiftJet (MvPolynomial.pderiv i P) S = MvPolynomial.pderiv i (shiftJet P S):=by
  classical
  change shiftMap S (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (shiftMap S P)
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftMap]
  | add P Q hP hQ => simp [map_add,hP,hQ]
  | mul_X P j ih =>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,
      MvPolynomial.pderiv_mul]
    by_cases hj:j = i
    · subst j
      simp [shiftMap,map_add]
    · simp [shiftMap,map_add,MvPolynomial.pderiv_X_of_ne hj]

private theorem partial_block (Γ:Finset K) (s:K → Polynomial K)
    (m:JetExp) (i:Fin 4) (P:Row 4) :
    block Γ s m (MvPolynomial.pderiv i P) =
      ((m i:Geom) + 1) • block Γ s (m + Finsupp.single i 1) P:=by
  funext γ
  change (shiftJet (MvPolynomial.pderiv i P) (extend (s γ.val))).coeff m =
    ((m i:Geom) + 1) • (shiftJet P (extend (s γ.val))).coeff (m + Finsupp.single i 1)
  rw [shift_partial,MvPolynomial.coeff_pderiv,Polynomial.smul_eq_C_mul,
    Polynomial.C_add,Polynomial.C_eq_natCast,Polynomial.C_1,mul_comm]

/-- The vector at a pivot survives differentiation in every occupied direction.
The previous blocks still vanish because lexicographic order respects addition. -/
private theorem pivot_le (Γ:Finset K) (s:K → Polynomial K) (n:ℕ) (hn:n < 332)
    (m:JetExp) (hm:m ∈ grade n) (i:Fin 4) :
    pivot Γ s (n+1) (m + Finsupp.single i 1) ≤ pivot Γ s n m:=by
  let a:= (m i:Geom) + 1
  have ha:a ≠ 0:=by
    letI:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
    have hlt:m i + 1 < K1.p:=by
      have h1:=Finsupp.le_degree i m
      have h2:=in_grade.mp hm
      have h3:333 < K1.p:=by decide
      omega
    unfold a
    rw [← Nat.cast_succ]
    intro hz
    exact not_le_of_gt hlt
      (Nat.le_of_dvd (Nat.succ_pos _) ((CharP.cast_eq_zero_iff Geom K1.p _).mp hz))
  let v:=Finsupp.single i (1:ℕ)
  let T:=before (grade (n+1)) (m + v)
  let B:=before (grade n) m
  let f:=testBlock Γ s (n+1) T (m + v)
  let g:=testBlock Γ s n B m
  change Module.finrank Geom f.range ≤ Module.finrank Geom g.range
  apply Submodule.finrank_mono
  rintro _ ⟨P,rfl⟩
  have hd:MvPolynomial.pderiv i P.val ∈ cut Γ s n B:=by
    refine ⟨partial_mem P.property.1 i,?_⟩
    intro u hu
    dsimp only [B,before] at hu
    obtain ⟨hdeg,hlt⟩:=Finset.mem_filter.mp hu
    have he:u + v ∈ T:=by
      dsimp only [T,before]
      apply Finset.mem_filter.mpr
      refine ⟨in_grade.mpr ?_,?_⟩
      · rw [map_add,in_grade.mp hdeg,show v = Finsupp.single i 1 from rfl,
          Finsupp.degree_single]
      · change toLex u + toLex v < toLex m + toLex v
        exact add_lt_add_of_lt_of_le hlt le_rfl
    rw [partial_block,P.property.2 _ he,smul_zero]
  let D:cut Γ s n B:= ⟨MvPolynomial.pderiv i P.val,hd⟩
  have heq:g D = a • f P:=partial_block Γ s m i P.val
  exact ⟨a⁻¹ • D,by rw [map_smul,heq,inv_smul_smul₀ ha]⟩

private theorem coordinate_sum (n:ℕ) (i:Fin 4) (f:JetExp → ℕ) :
    (∑ m ∈ grade (n+1),m i * f m) =
      ∑ u ∈ grade n,(u i + 1) * f (u + Finsupp.single i 1):=by
  classical
  let T:= (grade (n+1)).filter (fun m => 0 < m i)
  have sub:T ⊆ grade (n+1):=Finset.filter_subset _ _
  have he: (∑ m ∈ T,m i * f m) = ∑ m ∈ grade (n+1),m i * f m:=by
    refine Finset.sum_subset sub ?_
    intro m hm hnot
    have hz:m i = 0:=Nat.eq_zero_of_not_pos
      (fun hp => hnot (Finset.mem_filter.mpr ⟨hm,hp⟩))
    rw [hz,zero_mul]
  rw [← he]
  symm
  refine Finset.sum_bij (fun u _ => u + Finsupp.single i 1) ?_ ?_ ?_ ?_
  · intro u hu
    refine Finset.mem_filter.mpr ⟨in_grade.mpr ?_,?_⟩
    · rw [map_add,Finsupp.degree_single,in_grade.mp hu]
    · simp [Finsupp.add_apply]
  · intro u _ v _ h
    exact add_right_cancel h
  · intro m hm
    obtain ⟨hm',hp⟩:=Finset.mem_filter.mp hm
    have hle:Finsupp.single i 1 ≤ m:=Finsupp.single_le_iff.mpr hp
    obtain ⟨u,hu⟩:=le_iff_exists_add'.mp hle
    refine ⟨u,in_grade.mpr ?_,hu.symm⟩
    have hd:=in_grade.mp hm'
    rw [hu,map_add,Finsupp.degree_single] at hd
    omega
  · intro u _
    simp [Finsupp.add_apply]

private theorem degree_sum (m:JetExp): (∑ i:Fin 4,m i) = m.degree:=by
  rw [Finsupp.degree_apply]
  exact (Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)).symm

theorem point_losses (Γ:Finset K) (s:K → Polynomial K) (n:ℕ) (hn:n < 332) :
    (n+1) * (pointDim Γ s (n+1) - pointDim Γ s (n+2)) ≤
      (n+4) * (pointDim Γ s n - pointDim Γ s (n+1)):=by
  rw [loss_eq Γ s (n+1),loss_eq Γ s n,Finset.mul_sum,Finset.mul_sum]
  calc
    _ = ∑ m ∈ grade (n+1),∑ i:Fin 4,m i * pivot Γ s (n+1) m:=by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← Finset.sum_mul,degree_sum,in_grade.mp hm]
    _ = ∑ i:Fin 4,∑ m ∈ grade n,
        (m i + 1) * pivot Γ s (n+1) (m + Finsupp.single i 1):=by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => coordinate_sum n i (pivot Γ s (n+1))
    _ ≤ ∑ i:Fin 4,∑ m ∈ grade n,(m i + 1) * pivot Γ s n m:=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun m hm =>
        Nat.mul_le_mul_left _ (pivot_le Γ s n hn m hm i)
    _ = _:=by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← Finset.sum_mul,Finset.sum_add_distrib,degree_sum,in_grade.mp hm]
      simp

theorem point_equation (h:Good w Γ s) :
    ∃ P:Row 4,P ≠ 0 ∧ (∀ m ∈ P.support,m ∈ jetExponents24000) ∧
      Bounded (wideCut+1) P ∧ ∀ γ ∈ Γ,OrderAt P (extend (s γ)) 333:=by
  obtain ⟨P,hn,hp⟩:=order413_of_losses h (point_losses Γ s)
  exact ⟨P,hn,hp.1,hp.2⟩

end TaylorRanks


/-- Low-window specialization with no use of an earlier agreement threshold. -/
theorem family_layers {cap:ℕ} {u:P1.Words} {del:Finset I}
    {M:P1.ModelAt cap u del} (F:P1.FamilyAt 179497 M Γ) (hh:M.overhead ≤ 2403) :
    Antitone (U M.word) ∧
    mass ≤ (∑ r ∈ Finset.Icc 1 layers,Module.finrank GenericField (U M.word r)) ∧
    (∀ r,Module.finrank GenericField (U M.word r) ≤ slots) ∧
    (∀ r,∀ Q ∈ U M.word r,Q.support ⊆ jetColumns24000 ∧
      ∀ γ ∈ Γ,GenericOrder Q (extend (F.scalar γ)) r) ∧
    (∃ P:Row 4,P ≠ 0 ∧ P ∈ bank M.word (limit 269) ∧
      K1_13.TrueWeightLE P 4313947679 ∧ ∀ γ ∈ Γ,OrderAt P (extend (F.scalar γ)) 269) ∧
    88780220264565571967940000000 ≤
      ∑ r ∈ Finset.Icc 1 layers,pointDim Γ F.scalar r:=by
  have h:=good_of_family F hh
  obtain ⟨P,hn,hp,_⟩:=deep_generator M.word
  exact ⟨nested _,layer_mass _,dim_le _,
    fun r _ hQ => ⟨support_spanAt (t:=limit r) hQ,simultaneous h hQ⟩,
    ⟨P,hn,hp,generator_weight_deep (by decide) hp,generator_order h hp⟩,point_mass h⟩


end
end Koala6979.Part21
