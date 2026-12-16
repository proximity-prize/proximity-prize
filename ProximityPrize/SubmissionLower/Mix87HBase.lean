import ProximityPrize.SubmissionLower.Mix86Graph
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
private theorem divide_bound (U:Submodule K K[X]) (D:K[X]) (dn:D≠0) (length:ℕ)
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


def horiz (x:K) : Plane K →ₗ[K] K[X] where
  toFun Q:=Q.map (evalRingHom x)
  map_add' := by intro P Q;exact Polynomial.map_add _
  map_smul' := by
    intro r P
    ext i
    simp

theorem horiz_order (x v:K) (Q:Plane K) (r:ℕ)
    (ord:Q∈TerminalProjection.fibrePoint x v ^ r) :
    (Polynomial.X-C v)^r ∣ horiz x Q := by
  rw [X_sub_C_pow_dvd_iff,X_pow_dvd_iff]
  intro d hd
  have div:=(PadeJetOrder.point_order_iff Q x v r).mp ord d
  have small : (Polynomial.X-C x) ∣ (taylor (C v) Q).coeff d :=
    (dvd_pow_self _ (by omega : r-d≠0)).trans div
  have zero := dvd_iff_isRoot.mp small
  have shifted : Polynomial.map (evalRingHom x) (taylor (C v) Q) = taylor v (horiz x Q) := by
    rw [map_taylor]
    simp [horiz]
  have lt:=congrArg (fun p:K[X]=>p.coeff d) shifted
  change (taylor v (horiz x Q)).coeff d=0
  rw [←lt]
  rw [coeff_map]; exact zero

theorem horiz_ker (x:K) (Q:Plane K) (z:horiz x Q=0) :
    C (Polynomial.X-C x) ∣ Q := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [dvd_iff_isRoot]
  have c:=congrArg (fun p:K[X]=>p.coeff i) z
  simpa [horiz,IsRoot] using c

theorem horiz_order_drop (x v:K) (Q:Plane K) (r:ℕ)
    (ord:C (Polynomial.X-C x)*Q∈TerminalProjection.fibrePoint x v ^ r) :
    Q∈TerminalProjection.fibrePoint x v ^ (r-1) := by
  apply (PadeJetOrder.point_order_iff Q x v (r-1)).mpr
  intro i
  have div:=(PadeJetOrder.point_order_iff _ x v r).mp ord i
  rw [taylor_mul,taylor_C,coeff_C_mul] at div
  by_cases small:r ≤ i
  · rw [show r-1-i=0 by omega,pow_zero]
    exact one_dvd _
  rw [show r-i=r-1-i+1 by omega,pow_succ'] at div
  exact (mul_dvd_mul_iff_left (X_sub_C_ne_zero _)).mp div

theorem horiz_order_away (x y v:K) (ne:y≠x) (Q:Plane K) (r:ℕ)
    (ord:C (Polynomial.X-C x)*Q∈TerminalProjection.fibrePoint y v ^ r) :
    Q∈TerminalProjection.fibrePoint y v ^ r := by
  apply (PadeJetOrder.point_order_iff Q y v r).mpr
  intro i
  have div:=(PadeJetOrder.point_order_iff _ y v r).mp ord i
  rw [taylor_mul,taylor_C,coeff_C_mul] at div
  have cp : IsCoprime (Polynomial.X-C y) (Polynomial.X-C x) :=
    pairwise_coprime_X_sub_C Function.injective_id ne
  exact cp.pow_left.dvd_of_dvd_mul_left div

theorem horiz_box (x:K) (b j:ℕ) (Q:Plane K)
    (sub:C (Polynomial.X-C x)*Q∈box K (b+1) j) : Q∈box K b j := by
  by_cases z:Q=0
  · rw [z]; exact (box K b j).zero_mem
  have hn : C (Polynomial.X-C x)≠(0:Plane K) := C_ne_zero.mpr (X_sub_C_ne_zero x)
  obtain ⟨pq,qn⟩:=(PadeRank.mem_box (mul_ne_zero hn z)).mp sub
  rw [Pade.totalJet_mul hn z] at pq
  rw [natDegree_mul hn z,natDegree_C,zero_add] at qn
  have gt : 1 ≤ Pade.totalJet (C (Polynomial.X-C x)) := by
    have h:=(Pade.totalJet_le (C (Polynomial.X-C x)) _).mp le_rfl 0 1 (by simp)
    exact h
  exact (PadeRank.mem_box z).mpr ⟨by omega,qn⟩

theorem powerJet (G:Pade.Row K) (gp:G.primitive) (p:ℕ) :
    Pade.totalJet (G.polynomial^p)=G.graphDegree*p := by
  induction p with
  | zero =>
    simp only [pow_zero,Nat.mul_zero]
    have eq:=Pade.totalJet_mul (one_ne_zero: (1:Plane K)≠0) (one_ne_zero:(1:Plane K)≠0)
    rw [one_mul] at eq
    omega
  | succ p ih =>
    rw [pow_succ,Pade.totalJet_mul (pow_ne_zero _ (G.polynomial_ne gp)) (G.polynomial_ne gp),
      G.total_polynomial gp,ih,Nat.mul_succ]

theorem natDegree_le_jet (Q:Plane K) (qn:Q≠0) : Q.natDegree ≤ Pade.totalJet Q := by
  have n : Q.coeff Q.natDegree≠0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr qn
  have t:=(Pade.totalJet_le Q _).mp le_rfl Q.natDegree (Q.coeff Q.natDegree).natDegree
    (by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr n)
  omega

theorem horiz_cap (G:Pade.Row K) (gp:G.primitive) (x:K) (b j p:ℕ)
    (Q:Plane K) (hq:Q∈box K b j) (pn:horiz x Q≠0) (div:G.polynomial^p∣Q) :
    (horiz x Q).natDegree < ((horiz x G.polynomial)^p).natDegree +
      min (j-p) (b-G.graphDegree*p) := by
  obtain ⟨R,rfl⟩:=div
  have rn:R≠0 := by intro z;apply pn;rw [z,mul_zero,map_zero]
  have gn:=G.polynomial_ne gp
  have gpn:=pow_ne_zero p gn
  obtain ⟨pq,qn⟩:=(PadeRank.mem_box (mul_ne_zero gpn rn)).mp hq
  rw [Pade.totalJet_mul gpn rn,powerJet G gp] at pq
  rw [natDegree_mul gpn rn,natDegree_pow,G.slope_degree gp,Nat.mul_one] at qn
  have eq : horiz x (G.polynomial^p * R) = horiz x G.polynomial ^ p * horiz x R := by
    exact (show mapRingHom (evalRingHom x) (G.polynomial^p*R) =
      _ from by rw [_root_.map_mul,_root_.map_pow];rfl)
  rw [eq] at pn ⊢
  rw [natDegree_mul (left_ne_zero_of_mul pn) (right_ne_zero_of_mul pn)]
  have l : (horiz x R).natDegree ≤ R.natDegree := natDegree_map_le
  have t:=natDegree_le_jet R rn
  omega

private theorem horiz_coprime (P:K[X]) (v:K) (nz:P.eval v≠0) :
    IsCoprime P (Polynomial.X-C v) := by
  obtain ⟨q,hq⟩ : Polynomial.X-C v∣P-C (P.eval v) := by apply dvd_iff_isRoot.mpr;simp [IsRoot]
  refine ⟨C (P.eval v)⁻¹,-C (P.eval v)⁻¹*q,?_⟩
  have inv:C (P.eval v)⁻¹*C (P.eval v)=(1:K[X]) := by rw [←C_mul,inv_mul_cancel₀ nz,C_1]
  linear_combination C (P.eval v)⁻¹*hq+inv

def width (a n b j k:ℕ) : ℕ :=
  let p:=Pade.layers a n (b-1) (j-1) k
  min (j-p) (b-a*p)

theorem horiz_range (G:Pade.Row K) (gp:G.primitive) (V:Submodule K (Plane K))
    (b j k:ℕ) (s:Finset K) (v:K→K) (sub:V≤box K b j)
    (onS:∀ Q∈V,∀ y∈s,Q∈TerminalProjection.fibrePoint y (v y)^k)
    (hits:∀ y∈s,G.err v y=0) (many:2*G.graphDegree-1<s.card)
    (x:K) (miss:G.err v x≠0) (r:ℕ)
    (atX:∀ Q∈V,Q∈TerminalProjection.fibrePoint x (v x)^r) :
    finrank K ((horiz x).domRestrict V).range ≤ width G.graphDegree s.card b j k - r := by
  let p:=Pade.layers G.graphDegree s.card (b-1) (j-1) k
  have div (Q:Plane K) (hq:Q∈V) : G.polynomial^p∣Q := by
    by_cases qn:Q=0
    · rw [qn];exact dvd_zero _
    obtain ⟨pq,qn⟩:=(PadeRank.mem_box qn).mp (sub hq)
    exact Pade.forced_layers gp s v hits Q (b-1) (j-1) k (by omega) (by omega) (onS Q hq) many
  let D:K[X]:=horiz x G.polynomial
  have mn : D.eval (v x) ≠ 0 := by
    simpa [D,horiz,Pade.Row.polynomial,Pade.Row.err] using miss
  have dn:D≠0 := by intro z; apply mn; rw [z,eval_zero]
  let d := D^p * (Polynomial.X-C (v x))^r
  have nz:d≠0 := mul_ne_zero (pow_ne_zero _ dn) (pow_ne_zero _ (X_sub_C_ne_zero _))
  have deg : d.natDegree=(D^p).natDegree+r := by
    unfold d
    rw [natDegree_mul (pow_ne_zero _ dn) (pow_ne_zero _ (X_sub_C_ne_zero _)),
      natDegree_pow (Polynomial.X-_),natDegree_X_sub_C,Nat.mul_one]
  let length := (D^p).natDegree+min (j-p) (b-G.graphDegree*p)
  have size : length-d.natDegree=width G.graphDegree s.card b j k-r := by
    change length-d.natDegree=min (j-p) (b-G.graphDegree*p)-r
    unfold length;rw [deg];omega
  rw [←size]
  apply divide_bound _ d nz length
  · rintro _ ⟨Q,rfl⟩
    change D^p * (Polynomial.X-C (v x))^r ∣ horiz x Q.val
    apply (horiz_coprime D (v x) mn).pow.mul_dvd
    · have h:=map_dvd (mapRingHom (evalRingHom x)) (div Q.val Q.property)
      rw [_root_.map_pow] at h
      exact h
    · exact horiz_order x (v x) Q.val r (atX Q.val Q.property)
  · rintro _ ⟨Q,rfl⟩ pn
    exact horiz_cap G gp x b j p Q.val (sub Q.property) pn (div Q.val Q.property)

end
end Research6966.Mix87
