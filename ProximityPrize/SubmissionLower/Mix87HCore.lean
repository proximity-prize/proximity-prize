import ProximityPrize.SubmissionLower.Mix87HBase
namespace Research6966.Mix87
open Polynomial Finset Module
open PadeRank (Plane box)
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option Elab.async false
noncomputable section
variable {K:Type*} [Field K]

omit [Field K] in
private theorem least_load (off:Finset K) (pos:0<off.card) (load:K→ℕ)
    (ℓ:ℕ) (budget:∑ y∈off,load y≤ℓ) :
    ∃ x∈off,load x≤ℓ/off.card := by
  by_contra! h
  have large : off.card*(ℓ/off.card+1)≤ℓ := by
    refine le_trans ?_ budget
    simpa using
      (sum_le_sum (s:=off) (f:=fun _ => ℓ/off.card+1) (g:=load) fun y hy => h y hy)
  rw [Nat.mul_comm] at large
  have bound:=(Nat.le_div_iff_mul_le pos).mpr large
  omega

private theorem horiz_iter (G:Pade.Row K) (gp:G.primitive) (V:Submodule K (Plane K))
    (b j k r:ℕ) (s off:Finset K) (v:K→K) (sub:V≤box K b j)
    (onS:∀ Q∈V,∀ y∈s,Q∈TerminalProjection.fibrePoint y (v y)^k)
    (hits:∀ y∈s,G.err v y=0) (many:2*G.graphDegree-1<s.card)
    (miss:∀ y∈off,G.err v y≠0) (pos:0<off.card) (load:K→ℕ)
    (ℓ:ℕ) (budget:∑ y∈off,load y≤ℓ)
    (onO:∀ Q∈V,∀ y∈off,Q∈TerminalProjection.fibrePoint y (v y)^(r-load y)) :
    finrank K V ≤ ∑ t∈range b,
      (width G.graphDegree s.card (b-t) j k - (r - (ℓ+t)/off.card)) := by
  induction b generalizing V load ℓ with
  | zero =>
    exact (Submodule.finrank_mono sub).trans (by
      simp [PadeRank.box_dimension,PadeRank.positions])
  | succ b ih =>
    obtain ⟨x,hx,low⟩:=least_load off pos load ℓ budget
    let T:Plane K:=C (Polynomial.X-C x)
    have nz:T≠0:=C_ne_zero.mpr (X_sub_C_ne_zero x)
    let cut:=horiz x
    let f:V→ₗ[K]K[X]:=cut.domRestrict V
    let W:Submodule K (Plane K):=(V ⊓ cut.ker).comap (Algebra.lmul K (Plane K) T)
    have fit:W≤box K b j := by
      intro Q hQ
      exact horiz_box x b j Q (sub hQ.1)
    have onS' : ∀ Q∈W,∀ y∈s,Q∈TerminalProjection.fibrePoint y (v y)^k := by
      intro Q hQ y hy
      have ne : y≠x := by intro eq;exact miss x hx (eq ▸ hits y hy)
      exact horiz_order_away x y (v y) ne Q k (onS _ hQ.1 y hy)
    let load' (y:K):=load y + if x=y then 1 else 0
    have budget':∑ y∈off,load' y≤ℓ+1 := by
      unfold load'
      rw [sum_add_distrib,sum_ite_eq_of_mem off x (fun _=>1:K→ℕ) hx]
      omega
    have onO' : ∀ Q∈W,∀ y∈off,Q∈TerminalProjection.fibrePoint y (v y)^(r-load' y) := by
      intro Q hQ y hy
      by_cases eq:x=y
      · subst y
        unfold load'
        rw [ite_eq_left rfl,←Nat.sub_sub]
        exact horiz_order_drop x (v x) Q (r-load x) (onO _ hQ.1 x hx)
      · unfold load'
        rw [ite_eq_right eq,Nat.add_zero]
        exact horiz_order_away x y (v y) (Ne.symm eq) Q (r-load y) (onO _ hQ.1 y hy)
    let mult:W→ₗ[K]V:=((Algebra.lmul K (Plane K) T).comp W.subtype).codRestrict V
      (fun q=>q.property.1)
    let into:W→ₗ[K]f.ker:=mult.codRestrict _ (fun q=>q.property.2)
    have bij:Function.Bijective into := by
      constructor
      · intro p q eq
        exact Subtype.ext (mul_left_cancel₀ nz (congrArg (fun z:f.ker=>(z.val:Plane K)) eq))
      · intro p
        obtain ⟨q,eq⟩:=horiz_ker x (p.val:Plane K) p.property
        have qt:q∈W := by
          change C (Polynomial.X-C x)*q∈V ⊓ cut.ker
          rw [←eq]
          exact ⟨p.val.property,p.property⟩
        exact ⟨⟨q,qt⟩,Subtype.ext (Subtype.ext eq.symm)⟩
    have kerRank:finrank K W=finrank K f.ker := (LinearEquiv.ofBijective into bij).finrank_eq
    have finV : FiniteDimensional K ↥V :=
      Module.Finite.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)
    have head:=horiz_range G gp V (b+1) j k s v sub onS hits many x (miss x hx)
      (r-load x) (fun Q hQ=>onO Q hQ x hx)
    have tail:=ih W fit onS' load' (ℓ+1) budget' onO'
    rw [←LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥V) (V₂:=K[X]) f,
      ←kerRank,sum_range_succ',add_comm]
    apply Nat.add_le_add (tail.trans ?_) (head.trans ?_)
    · apply le_of_eq
      apply sum_congr rfl
      intro i _
      rw [show b+1-(i+1)=b-i by omega,show ℓ+(i+1)=ℓ+1+i by omega]
    · simp only [Nat.sub_zero,Nat.add_zero]
      omega

theorem horizontal_bound (G:Pade.Row K) (gp:G.primitive) (V:Submodule K (Plane K))
    (b j k r:ℕ) (s off:Finset K) (v:K→K) (sub:V≤box K b j)
    (onS:∀ Q∈V,∀ y∈s,Q∈TerminalProjection.fibrePoint y (v y)^k)
    (onO:∀ Q∈V,∀ y∈off,Q∈TerminalProjection.fibrePoint y (v y)^r)
    (hits:∀ y∈s,G.err v y=0) (many:2*G.graphDegree-1<s.card)
    (miss:∀ y∈off,G.err v y≠0) (pos:0<off.card) :
    finrank K V ≤ ∑ t∈range b,
      (width G.graphDegree s.card (b-t) j k - (r - t/off.card)) := by
  simpa only [Nat.zero_add] using horiz_iter G gp V b j k r s off v sub onS hits many miss pos
    (fun _=>0) 0 (by simp) (by simpa only [Nat.sub_zero] using onO)

end
end Research6966.Mix87
