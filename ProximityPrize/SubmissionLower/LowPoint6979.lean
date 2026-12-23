import ProximityPrize.SubmissionLower.LowRemoval6979
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace Koala6979.Join03
noncomputable section

open Finset
open P1 (I K node)
open K1_13 (Geom Row PoleData embed extend OrderAt InBox Shape)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Row4Bank24000
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b (genToGeo orderAtPrimeGen0 orderAtPrimeGen0_of_isPrime
  orderAtPrimeGen_zero_of_not_mem orderAtPrimeGen_ge_of_mem_symPow
  orderAtPrimeGen_pos_of_mem orderAtPrimeGen_mul height_comap_genToGeo_eq)
open Koala6978.Jet4.Subcase2bRoute (mem_symPow_comap_of_vanishesTo
  exists_sep_pair_of_height_two formallySmooth_residueField_of_height_two
  mem_maxPow_span_irred_iff)
open Koala6977.HigherDetect (Sym sym_iff PrimeCases)
open scoped BigOperators Classical
variable {w:Word} {Γ:Finset K} {s:Messages}
open MvPolynomial (pderiv)
variable {T:Finset Surface} {E:Jets}
variable {wt:Surface → ℕ}


section PointBlock

open Koala6978.Jet4.AlgGeo
open K1_13_2 (toRow)
open MvPolynomial
open scoped Pointwise

private def shift4 (x:Fin 4 → Polynomial Geom):Row 4 →+* Row 4:=
  eval₂Hom C (fun i => MvPolynomial.X i + C (x i))

private theorem shift4_C (x:Fin 4 → Polynomial Geom) (c:Polynomial Geom) :
    shift4 x (C c) = C c:=by
  rw [shift4,eval₂Hom_C]

private theorem shift4_X (x:Fin 4 → Polynomial Geom) (i:Fin 4) :
    shift4 x (MvPolynomial.X i) = MvPolynomial.X i + C (x i):=by
  rw [shift4,MvPolynomial.eval₂Hom_X']

private theorem shift4_cancel (x:Fin 4 → Polynomial Geom) (P:Row 4) :
    shift4 (-x) (shift4 x P) = P:=by
  have h: (shift4 (-x)).comp (shift4 x) = RingHom.id (Row 4):=by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,shift4_C,shift4_C,RingHom.id_apply]
    · intro i
      rw [RingHom.comp_apply,shift4_X,map_add,shift4_X,shift4_C,
        show (-x) i = -(x i) from rfl,map_neg,add_assoc,neg_add_cancel,add_zero,
        RingHom.id_apply]
  exact DFunLike.congr_fun h P

private theorem power_order4 {P:Row 4} {r:ℕ}
    (h: ∀ e ∈ P.support,r ≤ e.degree) (a:ℕ) :
    ∀ e ∈ (P^a).support,a * r ≤ e.degree:=by
  induction a with
  | zero =>
    intro e _
    rw [zero_mul]
    exact Nat.zero_le _
  | succ a ih =>
    intro e he
    rw [pow_succ] at he
    obtain ⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
    rw [map_add,Nat.succ_mul]
    exact Nat.add_le_add (ih u hu) (h v hv)

private theorem shift4_mem (x:Fin 4 → Polynomial Geom) (T:Row 4) (q:ℕ)
    (ht: ∀ e ∈ T.support,∃ i:Fin 4,q ≤ e i) :
    shift4 (-x) T ∈ frobeniusIdeal (RingHom.ker (eval x)) q:=by
  rw [MvPolynomial.as_sum T,map_sum]
  apply Ideal.sum_mem
  intro e he
  obtain ⟨i,hi⟩:=ht e he
  have hle:Finsupp.single i q ≤ e:=Finsupp.single_le_iff.mpr hi
  have hm:monomial e (T.coeff e) =
      (MvPolynomial.X i:Row 4)^q * monomial (e - Finsupp.single i q) (T.coeff e):=by
    rw [MvPolynomial.X_pow_eq_monomial,monomial_mul_monomial,one_mul,add_tsub_cancel_of_le hle]
  rw [hm,map_mul,map_pow]
  apply Ideal.mul_mem_right
  apply pow_mem_frobeniusIdeal
  apply RingHom.mem_ker.mpr
  rw [shift4_X,map_add,MvPolynomial.eval_X,MvPolynomial.eval_C,
    show (-x) i = -(x i) from rfl,add_neg_cancel]

private theorem order4_mem {P:Row 4} {S:Polynomial Geom} {r a q:ℕ}
    (h:OrderAt P S r) (ha:4*(q-1) < a*r) :
    P^a ∈ frobeniusIdeal (RingHom.ker (eval (K1_13.jet S (n:=4)))) q:=by
  let x:Fin 4 → Polynomial Geom:=K1_13.jet S
  rw [← shift4_cancel x (P^a),map_pow (shift4 x) P a]
  apply shift4_mem
  intro e he
  have hord: ∀ m ∈ (shift4 x P).support,r ≤ m.degree:=by
    intro m hm
    rw [Finsupp.degree_apply]
    exact h m hm
  have hdeg:=power_order4 hord a e he
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_four] at hdeg
  by_contra! hn
  have h0:=hn 0
  have h1:=hn 1
  have h2:=hn 2
  have h3:=hn 3
  omega

/- Split the coefficient variable as well as all four jet variables.
This retains a polynomial bound on the physical weight of the root. -/
private abbrev FlatRow:=MvPolynomial (Fin 5) Geom

private def flat:Row 4 ≃ₐ[Geom] FlatRow:=
  toRow.symm.trans (MvPolynomial.renameEquiv Geom (finSuccEquivLast (n:=4)).symm)

private theorem flat_weight (P:Row 4) (u:Option (Fin 4) → ℕ) :
    (flat P).weightedTotalDegree (u ∘ finSuccEquivLast (n:=4)) =
      (toRow.symm P).weightedTotalDegree u:=by
  change (MvPolynomial.rename (finSuccEquivLast (n:=4)).symm (toRow.symm P)).weightedTotalDegree
    (u ∘ finSuccEquivLast (n:=4)) = _
  rw [MvPolynomial.weightedTotalDegree_rename_of_injective
    (finSuccEquivLast (n:=4)).symm.injective]
  congr 1
  funext v
  simp only [Function.comp_apply,Equiv.apply_symm_apply]

private theorem flat_coord_weight {p:ℕ} [Fact p.Prime] [CharP Geom p] {τ:Type*}
    (b:Module.Basis τ Geom (FrobSpace Geom p 1)) (j:τ) (z:Fin 5 → Fin (p^1))
    (W:FlatRow) (hn:frobCoord p 1 b j z W ≠ 0) (v:Fin 5 → ℕ) :
    p * (frobCoord p 1 b j z W).weightedTotalDegree v ≤ W.weightedTotalDegree v:=by
  have hs: (frobCoord p 1 b j z W).support.Nonempty:=by
    by_contra h
    exact hn (support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h))
  obtain ⟨m,hm,he⟩:=Finset.exists_mem_eq_sup _ hs (fun e => Finsupp.weight v e)
  have hm' :p^1 • m + remToFinsupp z ∈ W.support:=by
    by_contra h
    have hz:=MvPolynomial.notMem_support_iff.mp h
    rw [MvPolynomial.mem_support_iff,coeff_frobCoord,hz,
      show (⟨0⟩:FrobSpace Geom p 1) = 0 from rfl,map_zero,Finsupp.zero_apply] at hm
    exact hm rfl
  have hle:=MvPolynomial.le_weightedTotalDegree v hm'
  rw [map_add] at hle
  have hfirst:Finsupp.weight v (p^1 • m) ≤ W.weightedTotalDegree v:=
    (Nat.le_add_right _ _).trans hle
  rw [map_nsmul,pow_one,smul_eq_mul] at hfirst
  rw [MvPolynomial.weightedTotalDegree,he]
  exact hfirst

private theorem flat_coord {p:ℕ} [Fact p.Prime] [CharP Geom p] {U:FlatRow}
    (hn:U ≠ 0) :
    ∃ G:FlatRow,G ≠ 0 ∧
      (∀ v:Fin 5 → ℕ,p * G.weightedTotalDegree v ≤ U.weightedTotalDegree v) ∧
      ∀ J:Ideal FlatRow,U ∈ frobeniusIdeal J (p^1) → G ∈ J:=by
  let b:=Module.Basis.ofVectorSpace Geom (FrobSpace Geom p 1)
  have hbot:frobeniusIdeal (⊥ :Ideal FlatRow) (p ^ 1) ≤ ⊥ :=by
    unfold frobeniusIdeal
    apply Ideal.span_le.mpr
    rintro y ⟨x,hx,hy⟩
    change y ∈ (⊥ :Ideal FlatRow)
    apply Ideal.mem_bot.mpr
    rw [hy,Ideal.mem_bot.mp hx,zero_pow (pow_ne_zero 1 (Fact.out:p.Prime).ne_zero)]
  by_contra hnone
  apply hn
  apply Ideal.mem_bot.mp
  refine hbot ?_
  apply mem_frobeniusIdeal_of_forall_frobCoord_mem p 1 b
  intro j z
  rw [Ideal.mem_bot]
  by_contra hG
  exact hnone ⟨frobCoord p 1 b j z U,hG,flat_coord_weight b j z U hG,
    fun J hJ => frobCoord_mem_of_mem_frobeniusIdeal p 1 b j z J hJ⟩


private theorem point_coord {p:ℕ} [Fact p.Prime] [CharP Geom p]
    {P:Row 4} {a r:ℕ} (hn:P ≠ 0) (ha:4*(p^1-1) < a*r)
    (ho: ∀ γ ∈ Γ,OrderAt P (extend (s γ)) r) :
    ∃ R:Row 4,R ≠ 0 ∧ (∀ γ ∈ Γ,K1_13.atJet R (extend (s γ)) = 0) ∧
      ∀ u:Option (Fin 4) → ℕ,p * (toRow.symm R).weightedTotalDegree u ≤
        a * (toRow.symm P).weightedTotalDegree u:=by
  have hU:flat (P^a) ≠ 0:=by
    intro hz
    exact pow_ne_zero a hn (flat.injective (hz.trans (map_zero flat).symm))
  obtain ⟨G,hG,hdeg,hm⟩:=flat_coord (p:=p) hU
  refine ⟨flat.symm G,fun hz => hG (flat.symm.injective
    (hz.trans (map_zero flat.symm).symm)),?_,?_⟩
  · intro γ hγ
    let J:=RingHom.ker (eval (K1_13.jet (extend (s γ)) (n:=4)))
    let φ:=flat.toRingEquiv.toRingHom
    let ψ:=flat.symm.toRingEquiv.toRingHom
    have hle:J.map φ ≤ J.comap ψ:=by
      apply Ideal.map_le_iff_le_comap.mpr
      intro y hy
      change flat.symm (flat y) ∈ J
      rwa [AlgEquiv.symm_apply_apply]
    have hm' :G ∈ J.map φ:=hm _ (map_frobeniusIdeal_le φ J (p^1)
      (Ideal.mem_map_of_mem φ (order4_mem (ho γ hγ) ha)))
    exact RingHom.mem_ker.mp (show flat.symm G ∈ J from hle hm')
  · intro u
    have h:=hdeg (u ∘ finSuccEquivLast (n:=4))
    rw [flat_weight,map_pow] at h
    rw [← flat_weight,AlgEquiv.apply_symm_apply]
    exact h.trans (MvPolynomial.weightedTotalDegree_pow_le u (toRow.symm P) a)

private theorem weight_iff (P:Row 4) (c:ℕ) (v:Fin 4 → ℕ) (b:ℕ) :
    (toRow.symm P).weightedTotalDegree (fun x => x.elim c v) ≤ b ↔
      ∀ m ∈ P.support,c * (P.coeff m).natDegree + m.weight v ≤ b:=by
  constructor
  · intro h m hm
    let k:= (P.coeff m).natDegree
    have hc: (toRow.symm P).coeff (m.optionElim k) ≠ 0:=by
      rw [← MvPolynomial.optionEquivRight_coeff_coeff]
      change ((toRow (toRow.symm P)).coeff m).coeff (P.coeff m).natDegree ≠ 0
      rw [AlgEquiv.apply_symm_apply,Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm)
    have hu:= (MvPolynomial.le_weightedTotalDegree (fun x:Option (Fin 4) => x.elim c v)
      (MvPolynomial.mem_support_iff.mpr hc)).trans h
    rw [Finsupp.weight_optionElim] at hu
    exact hu
  · intro h
    refine Finset.sup_le ?_
    intro e he
    have hc: (P.coeff e.some).coeff (e none) ≠ 0:=by
      have heq:=MvPolynomial.optionEquivRight_coeff_coeff (toRow.symm P) e.some (e none)
      rw [Finsupp.optionElim_some] at heq
      change ((toRow (toRow.symm P)).coeff e.some).coeff (e none) = _ at heq
      rw [AlgEquiv.apply_symm_apply] at heq
      rw [heq]
      exact MvPolynomial.mem_support_iff.mp he
    have hm:e.some ∈ P.support:=MvPolynomial.mem_support_iff.mpr fun hz =>
      hc (by rw [hz,Polynomial.coeff_zero])
    have hv:=Nat.add_le_add_right
      (Nat.mul_le_mul_left c (Polynomial.le_natDegree_of_ne_zero hc)) (e.some.weight v)
    have ht:=hv.trans (h e.some hm)
    rw [← Finsupp.weight_optionElim,Finsupp.optionElim_some] at ht
    exact ht

private theorem root_weight {P R:Row 4}
    (hc: ∀ u:Option (Fin 4) → ℕ,K1.p * (toRow.symm R).weightedTotalDegree u ≤
        14204710 * (toRow.symm P).weightedTotalDegree u)
    (c:ℕ) (v:Fin 4 → ℕ) (b d:ℕ)
    (h: ∀ m ∈ P.support,c * (P.coeff m).natDegree + m.weight v ≤ b)
    (num:14204710*b < K1.p*(d+1)) :
    ∀ m ∈ R.support,c * (R.coeff m).natDegree + m.weight v ≤ d:=by
  apply (weight_iff R c v d).mp
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left
  exact lt_of_le_of_lt ((hc (fun x => x.elim c v)).trans
    (Nat.mul_le_mul_left _ ((weight_iff P c v b).mpr h))) num

private theorem true_cap {P:Row 4} (hs: ∀ m ∈ P.support,m ∈ jetExponents24000)
    (hw:Part21.Bounded (Part21.wideCut+1) P) :
    ∀ m ∈ P.support,1 * (P.coeff m).natDegree +
      m.weight (fun i => 133671-i.val) ≤ 202432259999:=by
  intro m hm
  have hb:m.weight gradeWeight ≤ 32160:= (hs m hm).1
  have ht: (P.coeff m).natDegree + Part21.wt m < 202380000000:=hw m hm
  rw [P0_9_2.weight_eq_sum m gradeWeight] at hb
  rw [one_mul,P0_9_2.weight_eq_sum m (fun i => 133671-i.val)]
  unfold Part21.wt at ht
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hb
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at ht
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Fin.sum_univ_four,gradeWeight,one_mul] at hb
  rw [Fin.sum_univ_four] at ht ⊢
  change (P.coeff m).natDegree +
    (132046*m 0 + 132045*m 1 + 132044*m 2 + 132043*m 3) < 202380000000 at ht
  change (P.coeff m).natDegree +
    (133671*m 0 + 133670*m 1 + 133669*m 2 + 133668*m 3) ≤ 202432259999
  omega

/-- The physical root in §6. All four bounds use the same nonzero
coordinate, and the equation vanishes at every mark simultaneously. -/
theorem point_of_good_tight (h:Part21.Good w Γ s):
    ∃ R:Row 4,Point Γ s R ∧ K1_13.InBox (shape4 (Part21.generic R)) ⟨214,92,45⟩:=by
  obtain ⟨P,hn,hs,hw,ho⟩:=Part21.point_equation h
  obtain ⟨R,hr,he,hc⟩:=
    point_coord (p:=K1.p) (a:=14204710) (r:=600) hn (by decide) ho
  have jetBound (v:Fin 4 → ℕ) (b d:ℕ) (h: ∀ m ∈ P.support,m.weight v ≤ b)
      (num:14204710*b < K1.p*(d+1)) :
      (Part21.generic R).weightedTotalDegree v ≤ d:=by
    have h' :=root_weight hc 0 v b d (by simpa only [zero_mul,zero_add] using h) num
    rw [MvPolynomial.weightedTotalDegree,Part21.generic_support]
    refine Finset.sup_le fun m hm => ?_
    simpa only [zero_mul,zero_add] using h' m hm
  have best : K1_13.InBox (shape4 (Part21.generic R)) ⟨214,92,45⟩ := by
    refine ⟨?_,?_,?_⟩
    · rw [shape4_b_eq]
      exact jetBound gradeWeight 32160 214 (fun m hm => (hs m hm).1) (by decide)
    · exact jetBound oldWeight 13920 92 (fun m hm => (hs m hm).2.1) (by decide)
    · rw [shape4_t_eq]
      refine jetBound (Pi.single (3:Fin 4) 1) 4320 45 ?_ (by decide)
      intro m hm
      have t:m 3 ≤ 4320:= (hs m hm).2.2.1
      rw [Finsupp.weight_single_one_apply]
      exact t
  refine ⟨R,⟨hr,⟨best.1.trans (by decide),best.2.1.trans (by decide),best.2.2⟩,?_,he⟩,best⟩
  · intro m hm
    have ht:=root_weight hc 1 (fun i => 133671-i.val) 202432259999 (K1.p-1)
      (true_cap hs hw) (by decide) m hm
    rw [one_mul,P0_9_2.weight_eq_sum] at ht
    exact ht

theorem point_of_good (h:Part21.Good w Γ s): ∃ R:Row 4,Point Γ s R:=by
  obtain ⟨R,hp,_⟩:=point_of_good_tight h
  exact ⟨R,hp⟩

end PointBlock

end
end Koala6979.Join03
