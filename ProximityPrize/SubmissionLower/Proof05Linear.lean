import ProximityPrize.SubmissionLower.Proof05Surface
import ProximityPrize.SubmissionLower.Port79_19
import ProximityPrize.SubmissionLower.Port79_42

/-!
The linear part of the early price. At a regular base point the first
three Taylor coefficients determine every bounded homogeneous solution.
Intersecting the difference space with a proper site kernel drops its
dimension. Part42 gives the factor two on every such restriction.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace Koala6979.Proof05
noncomputable section

open Finset Polynomial
open K1_13 (Geom Row extend embed shape atJet)
open Part19 (Messages6979)
open Koala6978.Jet4.Subcase2bCore
open scoped Classical

section Taylor

private theorem binom_nonzero {n i:ℕ} (hi:i ≤ n) (hn:n < K1.p) :
    (n.choose i:Geom) ≠ 0:=by
  intro hz
  have hf:=K1_13_7_1.factorial_cast_ne_zero hn
  rw [← Nat.choose_mul_factorial_mul_factorial hi,Nat.cast_mul,Nat.cast_mul,hz,
    zero_mul,zero_mul] at hf
  exact hf rfl

private theorem iter_zero (x:Geom) (U:Polynomial Geom) (i j:ℕ) (hp:i+j < K1.p) :
    (hasseDeriv i (hasseDeriv j U)).eval x = 0 ↔ (hasseDeriv (i+j) U).eval x = 0:=by
  have h:=LinearMap.congr_fun (hasseDeriv_comp (R:=Geom) i j) U
  rw [LinearMap.comp_apply,LinearMap.smul_apply,nsmul_eq_mul] at h
  rw [h,eval_mul,eval_natCast,mul_eq_zero,or_iff_right (binom_nonzero (Nat.le_add_right i j) hp)]

private theorem first_term (x:Geom) (U V:Polynomial Geom) (k:ℕ)
    (h: ∀ j < k,(hasseDeriv j V).eval x = 0) :
    (hasseDeriv k (U*V)).eval x = U.eval x * (hasseDeriv k V).eval x:=by
  rw [hasseDeriv_mul,eval_finsetSum,sum_eq_single (0,k)]
  · simp [eval_mul]
  · intro z hz hne
    have he:z.1 + z.2 = k:=Finset.HasAntidiagonal.mem_antidiagonal.mp hz
    have hz0:z.1 ≠ 0:=by
      intro hzero
      exact hne (Prod.ext hzero (by simpa [hzero] using he))
    rw [eval_mul,h z.2 (by omega),mul_zero]
  · exact fun hn => (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add k))).elim

abbrev Coefficients:=Fin 4 → Polynomial Geom

def equation (c:Coefficients) (U:Polynomial Geom):Polynomial Geom:=
  ∑ i:Fin 4,c i * hasseDeriv i.val U

/-- Uniqueness for the homogeneous equation at an ordinary point. -/
theorem ode_zero (c:Coefficients) {x:Geom} (hx: (c 3).eval x ≠ 0)
    {U:Polynomial Geom} (hu:U.natDegree ≤ 132380) (he:equation c U = 0)
    (h0: ∀ i < 3,(hasseDeriv i U).eval x = 0):U = 0:=by
  have hd:U.natDegree < K1.p:=hu.trans_lt (by decide)
  have all (n:ℕ) (hn:n < K1.p): (hasseDeriv n U).eval x = 0:=by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h:n < 3
      · exact h0 n h
      let k:=n-3
      have hk:k+3 = n:=Nat.sub_add_cancel (by omega)
      have heval: (hasseDeriv k (equation c U)).eval x = 0:=by rw [he,map_zero,eval_zero]
      rw [equation,map_sum,eval_finsetSum,sum_eq_single_of_mem (3:Fin 4) (mem_univ _)] at heval
      · change (hasseDeriv k (c 3 * hasseDeriv 3 U)).eval x = 0 at heval
        have hlow (j:ℕ) (hj:j < k): (hasseDeriv j (hasseDeriv 3 U)).eval x = 0:=
          (iter_zero x U j 3 (by omega)).mpr (ih (j+3) (by omega) (by omega))
        rw [first_term x _ _ _ hlow,mul_eq_zero,or_iff_right hx,
          iter_zero x U k 3 (by omega),hk] at heval
        exact heval
      · intro i _ hi
        have hi' :i.val < 3:=by omega
        have hlow (j:ℕ) (hj:j ≤ k) :
            (hasseDeriv j (hasseDeriv i.val U)).eval x = 0:=
          (iter_zero x U j i.val (by omega)).mpr (ih (j+i.val) (by omega) (by omega))
        rw [first_term x _ _ _ (fun j hj => hlow j hj.le),hlow k le_rfl,mul_zero]
  apply Polynomial.taylor_injective x
  rw [map_zero]
  ext n
  rw [coeff_zero]
  by_cases h:n < K1.p
  · rw [taylor_coeff]
    exact all n h
  · exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)

def solutions (c:Coefficients):Submodule Geom (Polynomial Geom) where
  carrier:= {U | U.natDegree ≤ 132380 ∧ equation c U = 0}
  zero_mem' :=by simp [equation]
  add_mem' :=by
    rintro U V ⟨hu,he⟩ ⟨hv,hf⟩
    refine ⟨(natDegree_add_le _ _).trans (max_le hu hv),?_⟩
    unfold equation at he hf ⊢
    simp only [map_add,mul_add,sum_add_distrib,he,hf,add_zero]
  smul_mem' :=by
    rintro a U ⟨hu,he⟩
    refine ⟨(natDegree_smul_le _ _).trans hu,?_⟩
    unfold equation at he ⊢
    simp only [map_smul,mul_smul_comm,← Finset.smul_sum,he,smul_zero]

private def evalLinear (x:Geom):Polynomial Geom →ₗ[Geom] Geom where
  toFun U:=U.eval x
  map_add' :=by intro U V; rw [eval_add]
  map_smul' :=by intro a U; simp only [eval_smul,RingHom.id_apply]

theorem solution_rank (c:Coefficients) (hc:c 3 ≠ 0) :
    Module.Finite Geom (solutions c) ∧ Module.finrank Geom (solutions c) ≤ 3:=by
  obtain ⟨x,hx⟩: ∃ x:Geom,(c 3).eval x ≠ 0:=by
    by_contra! h
    exact hc (Polynomial.funext (fun x => by rw [h x,eval_zero]))
  let J:solutions c →ₗ[Geom] (Fin 3 → Geom):=
    LinearMap.pi fun i:Fin 3 =>
      ((evalLinear x).comp (hasseDeriv i.val)).comp (solutions c).subtype
  have hj:Function.Injective J:=by
    intro U V huv
    have hz:J (U-V) = 0:=by rw [map_sub,huv,sub_self]
    apply sub_eq_zero.mp
    apply Subtype.ext
    exact ode_zero c hx (U-V).property.1 (U-V).property.2 (fun i hi => congrFun hz ⟨i,hi⟩)
  exact ⟨FiniteDimensional.of_injective J hj,
    (LinearMap.finrank_le_finrank_of_injective hj).trans (by simp)⟩

end Taylor

section Occupancy

variable {w:P1.I → K1.K} {Γ:Labels} {s:Scalar}

/-- A site that misses at least one member imposes a proper equation on
the differences, provided it hits any member. -/
theorem affine_capacity (d:ℕ) (W:Submodule Geom (Polynomial Geom))
    (hf:Module.Finite Geom W) (hd:Module.finrank Geom W ≤ d)
    (hm:Messages6979 w Γ s)
    (hw: ∀ a ∈ Γ,∀ b ∈ Γ,extend (s a) - extend (s b) ∈ W) :
    Γ.card ≤ 2^d:=by
  induction d generalizing Γ W with
  | zero =>
    letI:=hf
    rw [pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    apply hm.extend_injective ha hb
    have h:=hw a ha b hb
    have hz:W = ⊥ :=Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    rw [hz,Submodule.mem_bot] at h
    exact sub_eq_zero.mp h
  | succ d ih =>
    letI:=hf
    rw [pow_succ']
    apply Part42.message_capacity Γ s w (by positivity:0 < 2^d) (fun γ hγ => (hm.degree γ hγ).trans (by decide)) hm.distinct hm.hits
    rintro i ⟨b,hb,hmiss⟩
    let T:=Γ.filter fun a => (s a).eval (P1.node i) = w i
    change T.card ≤ 2^d
    rcases T.eq_empty_or_nonempty with h | ⟨a,ha⟩
    · rw [h,card_empty]; exact Nat.zero_le _
    let L:=evalLinear (embed (P1.node i))
    let V:=W ⊓ L.ker
    have hv (a b:K1.K):L (extend (s a) - extend (s b)) =
        embed ((s a).eval (P1.node i)) - embed ((s b).eval (P1.node i)):=by
      change (extend (s a) - extend (s b)).eval (embed (P1.node i)) = _
      simp only [eval_sub,extend,eval_map_apply]
    have hlt:V < W:=by
      refine lt_of_le_not_ge (show V ≤ W from inf_le_left) ?_
      intro h
      have he:=LinearMap.mem_ker.mp (h (hw b hb a (mem_filter.mp ha).1)).2
      rw [hv,sub_eq_zero,(mem_filter.mp ha).2] at he
      exact hmiss (embed.injective he)
    have hdim:=Submodule.finrank_lt_finrank_of_lt hlt
    refine ih (Γ:=T) (W:=V) (Submodule.finiteDimensional_of_le hlt.le) (by omega)
      (hm.mono (filter_subset _ _)) ?_
    intro u hu v hv'
    obtain ⟨hu',heu⟩:=mem_filter.mp hu
    obtain ⟨hv'',hev⟩:=mem_filter.mp hv'
    exact ⟨hw u hu' v hv'',LinearMap.mem_ker.mpr (by rw [hv,heu,hev,sub_self])⟩

end Occupancy

section LinearRows

def linearCoefficients (g:Row 4):Coefficients:=
  fun i => g.coeff (Finsupp.single i 1)

private theorem single_of_linear {g:Row 4} (hb: (shape g).b ≤ 1)
    {e:Fin 4 →₀ ℕ} (he:e ∈ g.support) {i:Fin 4} (hi:0 < e i) :
    Finsupp.single i 1 = e:=by
  have h:e.sum (fun _ v => v) ≤ 1:=
    (Finset.le_sup (f:=fun a:Fin 4 →₀ ℕ => a.sum fun _ v => v) he).trans hb
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_four] at h
  ext j
  fin_cases i <;> fin_cases j <;> simp [Finsupp.single_apply] at hi ⊢ <;> omega

theorem leading_nonzero {g:Row 4} (hb: (shape g).b ≤ 1) (ht:0 < (shape g).t) :
    linearCoefficients g 3 ≠ 0:=by
  apply MvPolynomial.mem_support_iff.mp
  by_contra hn
  have hz:g.degreeOf 3 ≤ 0:=by
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Finset.sup_le
    intro e he
    by_contra! h
    exact hn (by rw [single_of_linear hb he h]; exact he)
  exact ht.not_ge hz

theorem linear_eval {g:Row 4} (hb: (shape g).b ≤ 1) (U:Polynomial Geom) :
    atJet g U = g.coeff 0 + equation (linearCoefficients g) U:=by
  let m:Fin 4 → (Fin 4 →₀ ℕ):=fun i => Finsupp.single i 1
  have hsub:g.support ⊆ insert 0 (univ.image m):=by
    intro e he
    by_cases hz:e = 0
    · exact mem_insert.mpr (Or.inl hz)
    have hex: ∃ i,0 < e i:=by
      by_contra! hall
      exact hz (Finsupp.ext fun i => Nat.eq_zero_of_le_zero (hall i))
    obtain ⟨i,hi⟩:=hex
    exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,single_of_linear hb he hi⟩)
  have h0:0 ∉ univ.image m:=by
    intro h
    obtain ⟨i,_,hi⟩:=mem_image.mp h
    have eq:=congrArg (fun e:Fin 4 →₀ ℕ => e i) hi
    simp [m] at eq
  have inj:Function.Injective m:=by
    intro i j h
    by_contra ne
    have eq:=congrArg (fun e:Fin 4 →₀ ℕ => e i) h
    simp [m,Finsupp.single_apply,ne,Ne.symm ne] at eq
  unfold atJet
  conv_lhs => rw [MvPolynomial.as_sum g,map_sum]
  rw [sum_subset hsub (fun e _ he => by
    rw [MvPolynomial.notMem_support_iff.mp he,map_zero,map_zero])]
  rw [sum_insert h0,MvPolynomial.eval_monomial,Finsupp.prod_zero_index,mul_one,
    sum_image inj.injOn]
  unfold equation
  refine congrArg (g.coeff 0 + ·) (sum_congr rfl fun i _ => ?_)
  simp [m,MvPolynomial.eval_monomial,linearCoefficients,K1_13.jet]

/-- Every assigned affine factor involving the fourth jet costs at most
eight labels, including marks on an exceptional coefficient fibre. -/
theorem linear_price {w:P1.I → K1.K} {Γ:Labels} {s:Scalar}
    (hm:Messages6979 w Γ s) {g:Row 4} (hb: (shape g).b ≤ 1) (ht:0 < (shape g).t)
    (hv: ∀ a ∈ Γ,atJet g (extend (s a)) = 0):Γ.card ≤ 8:=by
  obtain ⟨hf,hd⟩:=solution_rank (linearCoefficients g) (leading_nonzero hb ht)
  refine affine_capacity 3 (solutions (linearCoefficients g)) hf hd hm ?_
  intro a ha b hb'
  refine ⟨(natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans ((hm.degree a ha).trans (by decide)))
    (natDegree_map_le.trans ((hm.degree b hb').trans (by decide)))),?_⟩
  have he:= (hv a ha).trans (hv b hb').symm
  rw [linear_eval hb,linear_eval hb] at he
  have hdiff:=add_left_cancel he
  unfold equation at hdiff ⊢
  simp only [map_sub,mul_sub,sum_sub_distrib,hdiff,sub_self]

theorem linear_fibre {w:P1.I → K1.K} {Γ Δ:Labels} {s:Scalar}
    (hm:Messages6979 w Γ s) (hΔ:Δ ⊆ Γ) {f:Part25.NativeJets}
    (hi:Irreducible f) (hb: (shape4 f).b ≤ 1) (ht:0 < (shape4 f).t)
    (hv: ∀ a ∈ Δ,f ∈ point s a):Δ.card ≤ 8:=by
  obtain ⟨g,hg⟩:=representative hi
  exact linear_price (hm.mono hΔ) (g:=g) (by rwa [hg.shape_eq]) (by rwa [hg.shape_eq])
    (fun a ha => row_mem.mp (hg.mem (hv a ha)))

end LinearRows


end
end Koala6979.Proof05
