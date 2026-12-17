import ProximityPrize.SubmissionLower.Fro95Chart

/-! Apply the order-to-chart projection to a subspace inside an arbitrary box, in particular after stripping a fixed divisor. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace Fro95
open Koala6979.Part41 Koala6979.Part41.Pivot87
open Koala6978.Jet4.Subcase2bCore
open Koala6977.HigherDetect
open Koala6978.Jet4.AlgGeo (k1_p_prime)
open MvPolynomial Finset Module
open K1_13 (InBox Shape)
noncomputable section
variable {K ι:Type*} [Field K]
local notation "R" => MvPolynomial (Fin 4) K
local notation "q" => K1.p

variable (D:Surfaces K ι) {m:ℕ} {u:Shape}

structure RoomFits (m:ℕ) (u r:Shape):Prop where
  b:m*u.b + 4*m ≤ q*(r.b+1)
  j:m*u.j + 6*m ≤ q*(r.j+1)
  t:m*u.t + m ≤ q*(r.t+1)
theorem RoomFits.mul {r:Shape} (mfit:RoomFits m u r) (W:R) {e:Exp} (h:Top 1 W e)
    (hr:InBox (shape4 W) (scaled u m)) (v:Step m):
    W * monomial (ofStep v) (1:K) ∈ room r:=by
  have hd:=shape4_mul_eq h.ne (step_top (K:=K) v).ne
  have h0:(shape4 (monomial (ofStep v) (1:K))).b=bw (ofStep v):=by
    rw [shape4_b_eq,(step_top v).weight,wb]
  have supp:(monomial (ofStep v) (1:K)).support={ofStep v}:=by ext z;simp [eq_comm]
  have h1:(shape4 (monomial (ofStep v) (1:K))).j=jw (ofStep v):=by
    change weightedTotalDegree Fin.val _=_
    rw [weightedTotalDegree]
    simp [supp,wj]
  have h2:(shape4 (monomial (ofStep v) (1:K))).t=(ofStep v) 3:=by
    rw [shape4_t_eq,weightedTotalDegree]
    simp [supp,wt]
  apply mem_box4Submodule_iff.mpr
  rw [hd.1,hd.2.1,hd.2.2,h0,h1,h2]
  have a:=mfit.b
  have b:=mfit.j
  have c:=mfit.t
  simp only [InBox,scaled,bank,bw,jw,ofStep_apply] at hr ⊢
  omega

theorem amplifyIn (W:Submodule K (Jets K)) (k m:ℕ) (hm:0<m) {r:Shape}
    (cap:∀ f∈W,InBox (shape4 f) u) (order:∀ f∈W,OnAll D k f)
    (fit:RoomFits m u r):
    ∃ V:Submodule K (Jets K), Module.Finite K V ∧ V≤room r ∧
       (∀ f∈V,OnAll D (k*m) f) ∧ finrank K W * m^4 ≤ Module.finrank K V:=by
  classical
  let A:=Leading W
  have axes (e:A) (i:Fin 4):e.val i<u.b+1:=by
    obtain ⟨z,hz,he⟩:=e.property
    have le:=(held he.mem (cap z hz)).1
    unfold bw at le
    fin_cases i <;> simp <;> omega
  letI : Fintype A:=Fintype.ofInjective
    (fun e:A => fun i:Fin 4 => (⟨e.val i,axes e i⟩ : Fin (u.b+1)))
    (fun _ _ h=>Subtype.ext (Finsupp.ext fun i=>congrArg Fin.val (congrFun h i)))
  have hh (e:A) : Hit D k u 1 m (m • e.val):=by
    obtain ⟨z,hz,he⟩:=e.property
    apply Hit.times
    refine ⟨z,he,?_,?_⟩
    · simpa only [InBox,scaled,one_mul,mul_one] using cap z hz
    · simpa only [mul_one] using order z hz
  unfold Hit at hh
  choose z ht hp ho using hh
  let row : A × Step m → R:=fun v=>z v.1 * monomial (ofStep v.2) (1:K)
  let V:=Submodule.span K (Set.range row)
  have lin:LinearIndependent K row:=topLinear row _ (translateInj hm A)
    (fun v=>(ht v.1).mul (step_top v.2))
  refine ⟨V,Module.Finite.span_of_finite K (Set.finite_range row),?_,?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    exact fit.mul _ (ht v.1) (hp v.1) v.2
  · intro f hf i hi
    have _:=D.prime i hi
    refine Submodule.span_induction (p:=fun f _=>MemSymbolicPower (D.P i) (k*m) f)
        ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨v,rfl⟩
      unfold row MemSymbolicPower
      rw [map_mul]
      exact Ideal.mul_mem_right _ _ (ho v.1 i hi)
    · unfold MemSymbolicPower
      rw [map_zero]
      exact Ideal.zero_mem _
    · intro f g _ _ hf hg
      unfold MemSymbolicPower
      rw [map_add]
      exact Ideal.add_mem _ hf hg
    · intro c f _ hf
      unfold MemSymbolicPower
      rw [MvPolynomial.smul_eq_C_mul,map_mul]
      exact Ideal.mul_mem_left _ _ hf
  · dsimp only [V]
    rw [finrank_span_eq_card lin,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (topBound W)

theorem limited [Infinite K] [CharP K K1.p] (hs:Smooth D)
    (W:Submodule K (Jets K)) (k m:ℕ) (hm:0<m) {r:Shape}
    (cap:∀ f∈W,InBox (shape4 f) u) (order:∀ f∈W,OnAll D k f)
    (fit:RoomFits m u r) (hno:¬Chart85 D r) (hp:q ≤ k*m):
    finrank K W≤bound r m k:=by
  classical
  have _:Fact (Nat.Prime K1.p):=⟨k1_p_prime⟩
  rw [bound, if_pos hp]
  obtain ⟨a,b,minor,det⟩:=choosePair D.T D.P D.prime (fun i hi=>(hs i hi).1)
      (fun i hi=>(hs i hi).2.2)
  obtain ⟨V,hV,sub,ons,rank⟩:=amplifyIn D W k m hm cap order fit
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [show finrank K W*(2*m^4)=2*(finrank K W*m^4) by ring]
  refine (Nat.mul_le_mul_left 2 rank).trans ((sectorRoom r a b minor).rank hp V sub ?_)
  intro z hz h
  by_contra hn
  apply hno
  apply extract (sub hz) hn
  intro x hx
  have _:=D.prime x hx
  apply frob_of_hasse K1.p 1 (P:=D.P x) (h:=2) (by decide)
    (by simpa using (hs x hx).1.le) (hs x hx).2.1
  intro α hα
  exact (covered a b (ons z hz) h x hx).hasse (det x hx) α (p:=K1.p) (by simpa using hα)
end
end Fro95
