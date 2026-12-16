import ProximityPrize.SubmissionLower.Pivot87
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Koala6979.Part41.Pivot87
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}

def residue (e:Exp) := fun i=>e i % K1.p
private theorem coord {p:ℕ} [Fact p.Prime] [CharP F p] {τ:Type*}
    (b:Module.Basis τ F (FrobSpace F p 1)) (j:τ) (z:Fin 4 → Fin (p^1))
    (W:Jets F) (hn:frobCoord p 1 b j z W ≠ 0) (w:Weight) :
    p * (frobCoord p 1 b j z W).weightedTotalDegree w + Finsupp.weight w (remToFinsupp z)
       ≤ W.weightedTotalDegree w:=by
  classical
  obtain ⟨m,hm,he⟩:=Finset.exists_mem_eq_sup _ (support_nonempty.mpr hn)
    (fun e => Finsupp.weight w e)
  have hm' :p^1 • m + remToFinsupp z ∈ W.support:=by
    by_contra h
    have hz:=MvPolynomial.notMem_support_iff.mp h
    rw [MvPolynomial.mem_support_iff,coeff_frobCoord,hz,
      show (⟨0⟩:FrobSpace F p 1) = 0 from rfl,map_zero,Finsupp.zero_apply] at hm
    exact hm rfl
  have hle:=MvPolynomial.le_weightedTotalDegree w hm'
  rw [map_add,map_nsmul,smul_eq_mul,show (p^1)*(Finsupp.weight w m)=p*(Finsupp.weight w m) by rw [pow_one]] at hle
  rw [MvPolynomial.weightedTotalDegree,he]
  exact hle

private theorem coeff_exists {p:ℕ} [Fact p.Prime] [CharP F p] {τ:Type*}
    (b:Module.Basis τ F (FrobSpace F p 1)) (Q:Jets F) (e:Exp)
    (he:e∈Q.support) :
    ∃ (j:τ) (z:Fin 4 → Fin (p^1)),frobCoord p 1 b j z Q≠0 ∧
      ∀ i,remToFinsupp z i=e i % p:=by
  let z : Fin 4 → Fin (p^1) := fun i=>⟨e i%p,by rw [pow_one];exact Nat.mod_lt _ (Fact.out:p.Prime).pos⟩
  let q : Exp := Finsupp.equivFunOnFinite.symm (fun i=>e i/p)
  have hsum :p^1 • q + remToFinsupp z=e:=by
    ext i
    rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,show p^1 * q i = p * q i by rw [pow_one]]
    exact Nat.div_add_mod (e i) p
  let a:FrobSpace F p 1:=⟨Q.coeff e⟩
  have ha:a≠0:=fun hz => mem_support_iff.mp he (congrArg FrobSpace.val hz)
  have hj:∃ j,(b.repr a) j ≠ 0:=by
    by_contra! h
    apply ha
    apply b.repr.injective
    ext j
    rw [h,map_zero,Finsupp.zero_apply]
  obtain ⟨j,hj⟩:=hj
  refine ⟨j,z,?_,fun _=>rfl⟩
  intro hn
  apply hj
  have hval:=congrArg (fun U:Jets F=>U.coeff q) hn
  rw [coeff_frobCoord,hsum] at hval
  exact hval

private theorem in_powers {p:ℕ} [Fact p.Prime] [CharP F p] {Q:Jets F}
    (hht:∀ i ∈ D.T,(D.P i).height=2) (hpow:OnAll D (2*p^1) Q) (i:ι) (hi:i∈D.T):
    Q ∈ frobeniusIdeal (D.P i) (p^1):=by
  have _:=D.prime i hi
  have hi' : (D.P i).height ≤ (↑(2:ℕ):ℕ∞):=by simpa using (hht i hi).le
  exact mem_frobeniusIdeal_of_mem_maximalIdeal_pow p 1
    (P:=D.P i) (h:=2) (f:=Q) (by decide) hi' (hpow i hi)

theorem Hit.chart [CharP F K1.p]
    (hht:∀ i ∈ D.T,(D.P i).height=2) {k a:ℕ} {x r:Shape} {w:Weight} {e:Exp}
    (h:Hit D k x w a e) (ha:2*K1.p≤k*a)
    (hb:a*x.b<K1.p*(r.b+1)+(residue e 0+residue e 1+residue e 2+residue e 3))
    (hj:a*x.j<K1.p*(r.j+1)+(residue e 1+2*residue e 2+3*residue e 3))
    (ht:a*x.t<K1.p*(r.t+1)+residue e 3):Chart85 D r:=by
  classical
  have _:Fact (Nat.Prime K1.p):=⟨k1_p_prime⟩
  let b:=Module.Basis.ofVectorSpace F (FrobSpace F K1.p 1)
  obtain ⟨Q,hq,hbQ,ho⟩:=h
  obtain ⟨j,z,hG,hz⟩:=coeff_exists b Q e hq.mem
  let G:=frobCoord K1.p 1 b j z Q
  have hpow:OnAll D (2*K1.p^1) Q:=onAll_mono D ho (by rwa [pow_one])
  refine ⟨G,hG,?_,?_⟩
  · have aux {w:Weight} {y c d:ℕ} (hm:Q.weightedTotalDegree w≤a*y)
        (hp:a*y<K1.p*(c+1)+d) (hd:Finsupp.weight w (remToFinsupp z)=d) :
        G.weightedTotalDegree w ≤ c:=by
      have hh:=coord b j z Q hG w
      rw [hd] at hh
      by_contra! h
      have :=Nat.mul_le_mul_left K1.p h
      change K1.p * (c+1) ≤ K1.p * (frobCoord K1.p 1 b j z Q).weightedTotalDegree w at this
      omega
    unfold InBox scaled at hbQ
    unfold InBox
    rw [shape4_b_eq,shape4_t_eq] at hbQ ⊢
    exact ⟨aux hbQ.1 hb (by rw [wb];simp only [bw,hz,residue]),
      aux (w:=Fin.val) hbQ.2.1 hj (by rw [wj];simp only [jw,hz,residue]),
      aux hbQ.2.2 ht (by rw [wt];exact hz _)⟩
  · intro i hi
    have hu:=in_powers hht hpow i hi
    exact frobCoord_mem_of_mem_frobeniusIdeal K1.p 1 b j z (D.P i) hu

end
end Koala6979.Part41.Pivot87
