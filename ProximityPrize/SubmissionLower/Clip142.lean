import ProximityPrize.SubmissionLower.NativeAffineShave6978
set_option Elab.async false

namespace Research6966.Clip142
open Finset Module MvPolynomial WordSurfaceJets WordSurfaceInterpolation WordSurfaceMarks
variable {σ K ι I:Type*} [Fintype σ] [DecidableEq σ] [Field K] [Fintype I] [DecidableEq I] [Fintype ι]
noncomputable section
set_option maxHeartbeats 2800000

private theorem low_shift (p:σ→K) (k:ℕ) (pos:0<k) (Q:low σ K k) (w:σ→ℕ) (hw:∀ j,w j≤1) :
    shift p Q.val ∈ restrictWeightAtMost w (k-1) := by
  have h:Q.val∈restrictWeightAtMost (fun _:σ=>1) (k-1) := by
    apply mem_restrictWeightAtMost.mpr
    intro e he
    have d:e.degree<k:=Q.property he
    have eq:e.weight (fun _:σ=>1)=e.degree:=by rw [Finsupp.degree_eq_weight_one]
    omega
  apply bind₁_mem_restrictWeightAtMost (w:=fun _:σ=>1) _ h
  intro i
  exact (restrictWeightAtMost w 1).add_mem (X_mem_restrictWeightAtMost _ _ (hw i))
    (C_mem_restrictWeightAtMost _ (Nat.zero_le 1) _)

private theorem sep_weight (p:ι→σ→K) (rows:I→Pol σ K) (A D:ℕ) (w:σ→ℕ)
    (h:∀ i,rows i∈restrictWeightAtMost w D) (enough:∀ x,A≤(hits (p x) rows).card) (x:ι) :
    separator p rows 1 x∈restrictWeightAtMost w ((Fintype.card I-A)*D) := by
  classical
  let miss:=univ\hits (p x) rows
  have count:miss.card≤Fintype.card I-A := by
    have sz:=card_sdiff_add_card_eq_card (subset_univ (hits (p x) rows))
    rw [card_univ] at sz;dsimp [miss];have:=enough x;omega
  have tot: (∑_i∈miss,D)≤(Fintype.card I-A)*D := by simpa using Nat.mul_le_mul_right D count
  change (∏i∈miss,rows i)^1∈_
  rw [pow_one]
  exact restrictWeightAtMost_mono _ tot (prod_mem_restrictWeightAtMost (w:=w) miss (a:=fun _=>D)
    (p:=rows) (fun i _=>h i))

private theorem separator_orders (p:ι→σ→K) (rows:I→Pol σ K) (A d:ℕ) (enough:∀ x,A≤(hits (p x) rows).card)
    (shared:∀ x y,x≠y → ((hits (p x) rows)∩(hits (p y) rows)).card≤d) :
    (∀ x,eval (p x) (separator p rows 1 x)≠0) ∧
      (∀ x y,x≠y → shift (p x) (separator p rows 1 y)∈high σ K (A-d)) := by
  have s:=separator_spec p rows (fun j=>∑i,(rows i).degreeOf j)
    (fun i j=>single_le_sum (fun u _=>Nat.zero_le ((rows u).degreeOf j)) (mem_univ i)) A d 1 enough shared
  simpa only [one_mul] using s.2

private theorem choose2 (k:ℕ) : (k+1).choose 2*2=k*(k+1) := by
  have eq:=Nat.choose_succ_right_eq (k+1) 1
  simpa only [Nat.choose_one_right,Nat.add_sub_cancel,Nat.mul_comm] using eq

private theorem choose3 (k:ℕ) : (k+2).choose 3*6=k*(k+1)*(k+2) := by
  have e:=Nat.choose_succ_right_eq (k+2) 2
  rw [Nat.add_sub_cancel] at e
  have b:=choose2 (k+1)
  nlinarith only [congrArg (·*2) e,congrArg (·*k) b]

private def ordinate : Option (Fin 2)→ℕ:=fun i=>i.elim 1 (fun _=>0)
private def seed : Option (Fin 2)→ℕ:=fun i=>i.elim 0 (fun _=>1)

private theorem bidegree {P:Pol (Option (Fin 2)) K} {a b:ℕ} :
    P∈restrictBidegree (Fin 2) K a b ↔
    P∈restrictWeightAtMost ordinate a ∧ P∈restrictWeightAtMost seed b := by
  rw [mem_restrictBidegree,mem_restrictWeightAtMost,mem_restrictWeightAtMost]
  change (∀ e∈P.support,e none≤a ∧ e.some.degree≤b) ↔
    (∀ e∈P.support,e.weight ordinate≤a) ∧ (∀ e∈P.support,e.weight seed≤b)
  have aeq (e:Option (Fin 2)→₀ℕ):e.weight ordinate=e none:=Finsupp.weight_elim_one_zero e
  have beq (e:Option (Fin 2)→₀ℕ):e.weight seed=e.some.degree:=Finsupp.weight_elim_zero_one e
  constructor
  · intro h
    exact ⟨fun e he=>(aeq e).le.trans (h e he).1,fun e he=>(beq e).le.trans (h e he).2⟩
  · rintro ⟨h,g⟩ e he
    exact ⟨(aeq e).ge.trans (h e he),(beq e).ge.trans (g e he)⟩

def triple (n:ℕ) := n*(n+1)*(n+2)
theorem clipped (p:ι→Option (Fin 2)→K) (rows:I→Pol (Option (Fin 2)) K)
    (s A d t:ℕ) (tp : 0<t) (tk : t<A-d)
    (height:∀ i,rows i∈restrictBidegree (Fin 2) K 1 s)
    (enough:∀ x,A≤(hits (p x) rows).card)
    (shared:∀ x z,x≠z → ((hits (p x) rows)∩(hits (p z) rows)).card≤d) :
    Fintype.card ι * (triple (A-d) - triple (A-d-t)) ≤
      3 * (Fintype.card I-A+t) * ((Fintype.card I-A)*s+(A-d)) * ((Fintype.card I-A)*s+(A-d)+1) := by
  classical
  let k:=A-d
  let ycap:=Fintype.card I-A+t
  let S:=(Fintype.card I-A)*s+k
  have kp:0<k:=tp.trans tk
  have yp:0<ycap:=tp.trans_le (Nat.le_add_left _ _)
  have ks:k≤S:=Nat.le_add_left _ _
  let sep:=separator p rows 1
  let term (j:ι) (q:low (Option (Fin 2)) K (k-t)) :=
    sep j * shift (-(p j)) (q.val * MvPolynomial.X none ^ t)
  let rest : (ι → low (Option (Fin 2)) K (k-t)) →ₗ[K] Pol (Option (Fin 2)) K :=
    { toFun := fun q => ∑ j,term j (q j)
      map_add' := by
        intro a b
        simp only [Pi.add_apply,term,Submodule.coe_add,add_mul,map_add,mul_add,sum_add_distrib]
      map_smul' := by
        intro a b
        simp only [Pi.smul_apply,term,Submodule.coe_smul,smul_mul_assoc,map_smul,mul_smul_comm,
          RingHom.id_apply,Finset.smul_sum] }
  let box:=restrictBidegree (Fin 2) K (ycap-1) (S-1)
  have fit (x:ι) (Q:low (Option (Fin 2)) K k) :
      sep x * shift (-(p x)) Q.val ∈ box ⊔ LinearMap.range rest := by
    rw [Q.val.as_sum,map_sum,Finset.mul_sum]
    apply Submodule.sum_mem
    intro e he
    have ed : e.degree < k := Q.property he
    let a := Q.val.coeff e
    by_cases small : e none < t
    · apply Submodule.mem_sup_left
      apply bidegree.mpr
      have m : monomial e a ∈ restrictWeightAtMost ordinate (t-1) := by
        apply mem_restrictWeightAtMost.mpr
        intro f hf
        have hfe:=Finset.mem_singleton.mp (support_monomial_subset hf)
        rw [hfe,show e.weight ordinate = e none from Finsupp.weight_elim_one_zero e]
        omega
      have sx : shift (-(p x)) (monomial e a) ∈ restrictWeightAtMost ordinate (t-1) := by
        apply bind₁_mem_restrictWeightAtMost (w:=ordinate) _ m
        intro i
        exact (restrictWeightAtMost ordinate _).add_mem (X_mem_restrictWeightAtMost _ _ le_rfl)
          (C_mem_restrictWeightAtMost _ (Nat.zero_le _) _)
      let Q₀ : low (Option (Fin 2)) K k := ⟨monomial e a, by
        intro f hf
        have hfe:=Finset.mem_singleton.mp (support_monomial_subset hf)
        change f.degree<k
        exact hfe.symm ▸ ed⟩
      have first:=mul_mem_restrictWeightAtMost (sep_weight p rows A 1 ordinate (fun i=>(bidegree.mp (height i)).1) enough x) sx
      have second:=mul_mem_restrictWeightAtMost (sep_weight p rows A s seed (fun i=>(bidegree.mp (height i)).2) enough x)
        (low_shift (-(p x)) k kp Q₀ seed (fun q=>by cases q <;> simp [seed]))
      refine ⟨restrictWeightAtMost_mono _ ?_ first,restrictWeightAtMost_mono _ ?_ second⟩
      · dsimp [ycap];omega
      · dsimp [S];omega
    · apply Submodule.mem_sup_right
      let g:=Finsupp.single (none:Option (Fin 2)) t
      let f:=e-g
      have sub:g≤e:=Finsupp.single_le_iff.mpr (not_lt.mp small)
      have back : f+g=e:=tsub_add_cancel_of_le sub
      have sum : f.degree + t=e.degree:=by
        have h:=congrArg Finsupp.degree back
        rwa [map_add,show g.degree=t from Finsupp.degree_single _ _] at h
      let q : low (Option (Fin 2)) K (k-t):=⟨monomial f a,by
        intro u hu
        have huf:=Finset.mem_singleton.mp (support_monomial_subset hu)
        change u.degree<k-t
        rw [huf]
        omega⟩
      refine LinearMap.mem_range.mpr ⟨fun j=>if j=x then q else 0,?_⟩
      change ∑ j,term j (if j=x then q else 0) = _
      rw [Finset.sum_eq_single x,if_pos rfl]
      · change sep x * shift (-(p x)) (monomial f a * MvPolynomial.X none ^ t) = _
        rw [← monomial_add_single,back]
      · intro j _ ne
        rw [if_neg ne]
        simp [term]
      · simp
  obtain ⟨own,other⟩:=separator_orders p rows A d enough shared
  have onto:=interpolate_on p k (box ⊔ LinearMap.range rest) sep fit own other
  have dim:=LinearMap.finrank_le_finrank_of_surjective onto
  have dim' := dim.trans ((Nat.le_add_right _ _).trans (Submodule.finrank_sup_add_finrank_inf_eq box (LinearMap.range rest)).le)
  have total:=dim'.trans (Nat.add_le_add_left (LinearMap.finrank_range_le rest) _)
  have localDim (n:ℕ) (hn:0<n):finrank K (Local (Option (Fin 2)) K n)=(n+2).choose 3 := by
    have v:=local_dimension (σ:=Option (Fin 2)) (K:=K) (n-1)
    rw [Nat.sub_add_cancel hn,Fintype.card_option,Fintype.card_fin] at v
    rwa [show n-1+(2+1)=n+2 by omega] at v
  have kd : 0<k-t:=Nat.sub_pos_of_lt tk
  dsimp only [box] at total
  rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,localDim k kp,
      finrank_restrictBidegree,Nat.card_fin,Nat.sub_add_cancel yp,show S-1+2=S+1 by omega,
      Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      (LinearEquiv.ofBijective _ (read_bijective (σ:=Option (Fin 2)) (K:=K) (k-t))).finrank_eq,
      localDim _ kd] at total
  change Fintype.card ι * (triple k - triple (k-t)) ≤ 3 * ycap * S * (S+1)
  unfold triple
  rw [Nat.mul_sub]
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith only [Nat.mul_le_mul_right 6 total,congrArg (Fintype.card ι*·) (choose3 k),
    congrArg (Fintype.card ι*·) (choose3 (k-t)),congrArg ((3*ycap)*·) (choose2 S)]

end
end Research6966.Clip142
