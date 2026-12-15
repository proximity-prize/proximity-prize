import ProximityPrize.SubmissionLower.Mix86Rank
namespace Research6966.Mix86
open Polynomial Finset Module
open PadeRank (Plane box mem_box imageAllowance)
open Pade (Row totalJet totalJet_le totalJet_mul)
set_option maxSynthPendingDepth 16
open scoped Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
variable {K:Type*} [Field K]

-- These restricted evaluation and rank calculations follow PadeRank.
private def restriction (A B:K[X]) (j:ℕ) : Plane K →ₗ[K] K[X] where
  toFun Q:= ∑ i∈range j,Q.coeff i*B^i*A^(j-1-i)
  map_add' := by intro P Q;simp [add_mul,sum_add_distrib]
  map_smul' := by intro r P;simp [Finset.smul_sum]

private theorem restriction_eq (A B:K[X]) {Q:Plane K} {j:ℕ} (hj:Q.natDegree<j) :
    restriction A B j Q=TerminalProjection.cleared A B Q (j-1) := by
  rw [TerminalProjection.cleared,Q.sum_over_range' (fun _=>by simp) j hj]
  rfl

private theorem mem_quotient_box {G:Row K} (gp:G.primitive) {Q:Plane K} {b j:ℕ}
    (mem:G.polynomial*Q∈box K b j) : Q∈box K (b-G.graphDegree) (j-1) := by
  by_cases z:Q=0
  · rw [z];exact (box ..).zero_mem
  obtain ⟨first,second⟩ := (mem_box (mul_ne_zero (G.polynomial_ne gp) z)).mp mem
  rw [totalJet_mul (G.polynomial_ne gp) z,G.total_polynomial gp] at first
  rw [natDegree_mul (G.polynomial_ne gp) z,G.slope_degree gp] at second
  exact (mem_box z).mpr ⟨by omega,by omega⟩

private theorem effective_slope {Q:Plane K} {b j:ℕ} (bp:0<b) (jp:0<j) (h:Q∈box K b j) :
    Q.natDegree < min b j := by
  by_cases z:Q=0
  · simp only [z,natDegree_zero];exact lt_min bp jp
  have ⟨bt,sj⟩ := (mem_box z).mp h
  have ne:Q.coeff Q.natDegree≠0 := by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr z
  have le:=(totalJet_le Q _).mp le_rfl Q.natDegree (Q.coeff Q.natDegree).natDegree
    (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr ne)
  exact lt_min (by omega) sj

private theorem divisible_dimension (U:Submodule K K[X]) (D:K[X]) (dn:D≠0) (length:ℕ)
    (div:∀P∈U,D∣P) (cap:∀P∈U,P≠0 → P.natDegree<length) :
    finrank K U≤length-D.natDegree := by
  let T:=U.comap (Algebra.lmul K K[X] D)
  let mult:T→ₗ[K]U:=((Algebra.lmul K K[X] D).comp T.subtype).codRestrict U (fun q=>q.property)
  have bij:Function.Bijective mult := by
    constructor
    · intro x y eq;exact Subtype.ext (mul_left_cancel₀ dn (congrArg Subtype.val eq))
    · intro p
      obtain ⟨q,eq⟩:=div p.val p.property
      exact ⟨⟨q,by change D*q∈U;rw [←eq];exact p.property⟩,Subtype.ext eq.symm⟩
  let L:=length-D.natDegree
  have sub:T≤degreeLT K L := by
    intro q hq
    by_cases zero:q=0
    · rw [zero];exact (degreeLT K L).zero_mem
    have paid:=cap (D*q) hq (mul_ne_zero dn zero)
    rw [natDegree_mul dn zero] at paid
    apply (mem_degreeLT).mpr
    rw [degree_eq_natDegree zero,Nat.cast_lt]
    dsimp [L];omega
  rw [←(LinearEquiv.ofBijective mult bij).finrank_eq]
  apply (Submodule.finrank_mono sub).trans
  have eq:finrank K (degreeLT K L)=L := by simpa using (degreeLTEquiv K L).finrank_eq
  exact eq.le

private theorem restricted_range {G:Row K} (gp:G.primitive) (ys:Finset K) (v:K→K)
    (graph:∀ y∈ys,G.err v y=0) (b j k:ℕ) (bp:0<b) (jp:0<j)
    (V:Submodule K (Plane K)) (sub:V≤box K b j)
    (contact:∀ (Q:Plane K),Q∈V → ∀ y∈ys,Q∈(TerminalProjection.fibrePoint y (v y))^k) :
    finrank K ((restriction G.a G.b (min b j)).domRestrict V).range ≤ imageAllowance b j G.graphDegree ys.card k := by
  classical
  let p:V→ₗ[K] K[X]:=(restriction G.a G.b (min b j)).comp V.subtype
  let d:K[X]:=(∏ y∈ys,(Polynomial.X-C y))^k
  have nz:d≠0:=pow_ne_zero _ (prod_ne_zero_iff.mpr (fun y _=>X_sub_C_ne_zero y))
  have dn:d.natDegree=ys.card*k := by
    dsimp [d];rw [natDegree_pow,natDegree_prod _ _ (fun y _=>X_sub_C_ne_zero y)]
    simp [Nat.mul_comm]
  let n:=b+(G.graphDegree-1)*min (b-1) (j-1)
  change finrank K p.range≤n-ys.card*k
  rw [←dn]
  apply divisible_dimension p.range d nz n
  · rintro _ ⟨Q,rfl⟩
    have fit:=effective_slope bp jp (sub Q.property)
    change d∣restriction G.a G.b (min b j) Q.val
    rw [restriction_eq G.a G.b fit]
    apply TerminalProjection.all_sheets G.a G.b _ ys v _ k (by omega)
    intro y hy
    have hit:=sub_eq_zero.mp (graph y hy)
    have regular:G.a.eval y≠0 := by
      intro zero
      change G.a.eval y*v y=G.b.eval y at hit
      obtain ⟨l,w,bz⟩:=gp.2
      have test:=congrArg (eval y) bz
      simp [←hit,zero] at test
    exact ⟨regular,hit,contact Q.val Q.property y hy⟩
  · rintro _ ⟨Q,rfl⟩ pn
    have qn:Q.val≠0:=by intro z;apply pn;change restriction G.a G.b (min b j) Q.val=0;rw [z,map_zero]
    obtain ⟨bt,sj⟩ := (mem_box qn).mp (sub Q.property)
    have fit := effective_slope bp jp (sub Q.property)
    change (restriction G.a G.b (min b j) Q.val).natDegree<n
    rw [restriction_eq G.a G.b fit]
    have width:=TerminalProjection.ordinate_width G.a G.b Q.val ((min b j)-1) G.graphDegree (b-1)
      (by omega) (by unfold Row.graphDegree;omega) (by unfold Row.graphDegree;omega)
      (le_max_right ..) (fun i hi=>by
        have ne:=mem_support_iff.mp hi
        have bh:=(totalJet_le Q.val _).mp le_rfl i (Q.val.coeff i).natDegree
          (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr ne)
        omega)
    dsimp [n];rw [show min (b-1) (j-1)=min b j-1 by omega];omega


/-- Each graph restriction lowers the remaining order at points of the
graph by one. The order at each point outside the graph is preserved. -/
theorem graph_bound (V:Submodule K (PadeRank.Plane K)) (b j k r:ℕ)
    (s off:Finset K) (v:K→K) (dis:Disjoint s off) (sub:V≤PadeRank.box K b j)
    (onS:∀ Q∈V,∀ y∈s,Q∈TerminalProjection.fibrePoint y (v y)^k)
    (onO:∀ Q∈V,∀ y∈off,Q∈TerminalProjection.fibrePoint y (v y)^r)
    (G:Pade.Row K) (gp:G.primitive) (a:ℕ) (ga:G.graphDegree=a) (ap:1≤a)
    (hits:∀ y∈s,G.err v y=0) (misses:∀ y∈off,G.err v y≠0)
    (t:ℕ) (tk:t≤k) (tj:t≤j) (tb:t*a≤b) :
    Module.finrank K V ≤ (∑ i∈range t,(b-a*i+(a-1)*(j-1-i)-s.card*(k-i)))+
      (∑ i∈range (j-t),(b-a*t-i-s.card*(k-t-i)-off.card*(r-i))) := by
  classical
  subst a
  induction t generalizing b j k V with
  | zero =>
    simpa using rank_bound V b j k r s off v dis sub onS onO
  | succ t ih =>
    cases k with
    | zero => omega
    | succ k =>
      have bp:0<b:=by rw [Nat.succ_mul] at tb;omega
      have jp:0<j:=by omega
      let a:=G.graphDegree
      let cut:=restriction G.a G.b (min b j)
      let f:=cut.domRestrict V
      let T:Submodule K (Plane K):=(V ⊓ cut.ker).comap (Algebra.lmul K (Plane K) G.polynomial)
      have fit:T≤box K (b-a) (j-1) := by
        intro Q h
        exact mem_quotient_box gp (sub h.1)
      have newContact : ∀ Q∈T,∀ y∈s,Q∈(TerminalProjection.fibrePoint y (v y))^k := by
        intro Q h y hy
        have hit:=sub_eq_zero.mp (hits y hy)
        have reg:G.a.eval y≠0 := by
          intro z
          change G.a.eval y*v y=G.b.eval y at hit
          obtain ⟨l,w,bz⟩:=gp.2
          have bad:=congrArg (eval y) bz
          simp [←hit,z] at bad
        exact PadeJetOrder.strip G.a G.b Q y (v y) k reg hit (onS _ h.1 y hy)

      have outside : ∀ Q∈T,∀ y∈off,Q∈(TerminalProjection.fibrePoint y (v y))^r := by
        intro Q h y hy
        have miss:G.a.eval y*v y≠G.b.eval y:=sub_ne_zero.mp (misses y hy)
        exact PadeJetOrder.strip_off G.a G.b Q y (v y) r miss (onO _ h.1 y hy)
      let mult:T→ₗ[K]V:=((Algebra.lmul K (Plane K) G.polynomial).comp T.subtype).codRestrict V
        (fun q=>q.property.1)
      let into:T→ₗ[K]f.ker:=mult.codRestrict _ (fun q=>q.property.2)
      have bij:Function.Bijective into := by
        constructor
        · intro x y eq
          exact Subtype.ext (mul_left_cancel₀ (G.polynomial_ne gp) (congrArg (fun z:f.ker=>(z.val:Plane K)) eq))
        · intro p
          have div:G.polynomial∣(p.val:Plane K) := by
            by_contra nd
            have hj:=effective_slope bp jp (sub p.val.property)
            have no:=TerminalProjection.nonzero_of_avoids G.a G.b (p.val:Plane K) (min b j-1)
              (by omega) gp.1 (G.polynomial_primitive gp) nd
            apply no
            rw [←restriction_eq G.a G.b hj]
            exact p.property
          obtain ⟨q,eq⟩:=div
          have qt:q∈T := by
            change G.polynomial*q∈V ⊓ cut.ker
            rw [←eq]
            exact ⟨p.val.property,p.property⟩
          exact ⟨⟨q,qt⟩,Subtype.ext (Subtype.ext eq.symm)⟩
      have kerRank:finrank K T=finrank K f.ker := (LinearEquiv.ofBijective into bij).finrank_eq
      have finV : FiniteDimensional K ↥V := Module.Finite.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)
      have dim:=LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥V) (V₂:=K[X]) f

      have roots := restricted_range gp s v hits b j (k+1) bp jp V sub onS
      change finrank K f.range ≤ imageAllowance b j a s.card (k+1) at roots
      unfold imageAllowance at roots
      have term : finrank K f.range ≤ b+(a-1)*(j-1)-s.card*(k+1) :=
        roots.trans (Nat.sub_le_sub_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (min_le_right _ _)) _) _)
      have tb': t*a ≤ b-a := by
        change (t+1)*a≤b at tb
        rw [Nat.succ_mul] at tb
        omega
      have prev:=ih T (b-a) (j-1) k fit newContact outside (by omega) (by omega) tb'
      rw [←dim,←kerRank,Finset.sum_range_succ',add_comm _ (b-a*0+(a-1)*(j-1-0)-s.card*(k+1-0))]
      simp only [Nat.mul_zero,Nat.sub_zero]
      rw [add_assoc]
      apply Nat.add_le_add term

      have xx (i:ℕ) : b-a*(i+1)=b-a-a*i := by rw [Nat.mul_succ];omega
      have yy (i:ℕ) : j-1-(i+1)=j-1-1-i := by omega
      have zz : j-(t+1)=j-1-t := by omega
      apply le_of_le_of_eq prev
      congr 1
      · apply sum_congr rfl
        intro i _
        rw [xx i,yy i,Nat.add_sub_add_right]
      · rw [xx t,zz,Nat.add_sub_add_right]

end
end Research6966.Mix86

