import ProximityPrize.SubmissionLower.Fro95Lift
import ProximityPrize.SubmissionLower.Fro95Detect
import ProximityPrize.SubmissionLower.Occupy85
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Fro95
open Koala6979.Part41 Koala6979.Part41.Pivot87 Koala6977.HigherDetect
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}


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


theorem extract [CharP F K1.p] {r:Shape} {Q:Jets F} (h:Q∈room r) (hn:Q≠0)
    (hf:∀i∈D.T,Q∈frobeniusIdeal (D.P i) (K1.p^1)):Chart85 D r:=by
  classical
  have _:Fact (Nat.Prime K1.p):=⟨k1_p_prime⟩
  let b:=Module.Basis.ofVectorSpace F (FrobSpace F K1.p 1)
  obtain ⟨e,he⟩:=support_nonempty.mpr hn
  obtain ⟨j,z,hG,_⟩:=coeff_exists b Q e he
  let G:=frobCoord K1.p 1 b j z Q
  refine ⟨G,hG,?_,fun i hi=>frobCoord_mem_of_mem_frobeniusIdeal K1.p 1 b j z (D.P i) (hf i hi)⟩
  have aux {w:Weight} {c:ℕ} (hm:Q.weightedTotalDegree w≤K1.p*(c+1)-1) :
      G.weightedTotalDegree w ≤ c:=by
    have hh:=coord b j z Q hG w
    by_contra! h
    have :=Nat.mul_le_mul_left K1.p h
    change K1.p * (c+1) ≤ K1.p * (frobCoord K1.p 1 b j z Q).weightedTotalDegree w at this
    have pos:0<K1.p*(c+1):=Nat.mul_pos (Nat.Prime.pos k1_p_prime) (Nat.succ_pos _)
    omega
  have hbQ:=mem_box4Submodule_iff.mp h
  unfold InBox at hbQ ⊢
  rw [shape4_b_eq,shape4_t_eq] at hbQ ⊢
  exact ⟨aux hbQ.1,aux (w:=Fin.val) hbQ.2.1,aux hbQ.2.2⟩

theorem dropIter {P:Ideal (Jets F)} [P.IsPrime] (v:Fin 4 → F) {d:ℕ} (n:ℕ)
    {z:Jets F} (hz:Sym P (d+n) z) :Sym P d ((dir v)^[n] z):=by
  induction n generalizing z with
  | zero=>exact hz
  | succ n ih=>
    rw [Function.iterate_succ_apply]
    exact ih (dir_sym v hz)

theorem covered (a b:Fin 4 → F) {s:ℕ} {z:Jets F} (hz:OnAll D s z)
    (zero:∀ i j:ℕ,i+j=s → (dir a)^[i] ((dir b)^[j] z)=0)
    (x:ι) (hx:x∈D.T) :Covered (D.P x) a b z:=by
  have _:=D.prime x hx
  intro i j
  by_cases low:i+j<s
  · have h:=onAll_mono D hz (show 1+i+j≤s by omega) x hx
    exact sym_one.mp (dropIter a i (dropIter b j h))
  have ha:Function.Commute (dir a) (dir b):=dir_comm a b
  let l:=min i s
  let t:=s-l
  have h:=zero l t (by unfold t l;omega)
  conv =>
    arg 2
    rw [show i=i-l+l by unfold l;omega,show j=j-t+t by unfold t l;omega,
      Function.iterate_add_apply,Function.iterate_add_apply,
      (ha.iterate_left l |>.iterate_right (j-t)) _,h,
      Function.iterate_fixed (show dir b 0=0 from map_zero (direction b)),
      Function.iterate_fixed (show dir a 0=0 from map_zero (direction a))]
  exact Ideal.zero_mem _

def Smooth (D:Surfaces F ι) : Prop:=∀ i, ∀h:i∈D.T,letI:=D.prime i h
  (D.P i).height = 2 ∧
  Algebra.FormallySmooth F (IsLocalRing.ResidueField (Localization.AtPrime (D.P i))) ∧
  ∃ f g:Jets F,f ∈ D.P i ∧ g ∈ D.P i ∧ ∃ j l:Fin 4,
    pderiv j f * pderiv l g - pderiv l f * pderiv j g ∉ D.P i

def bound (r:Shape) (m k:ℕ):ℕ :=
  if K1.p ≤ k*m then ((2*K1.p-1-k*m)*(2*K1.p-k*m)*grid r)/(2*m^4)
  else supportSize

theorem nochart [Infinite F] [CharP F K1.p] (hs:Smooth D)
    (hb:BankColumns J) (hc:J.card=supportSize)
    {r:Shape} {m:ℕ} (hm:0<m) (fit:Fits m r) (hno:¬Chart85 D r) (k:ℕ):
    ranks D J k≤bound r m k:=by
  classical
  have _:Fact (Nat.Prime K1.p):=⟨k1_p_prime⟩
  unfold bound
  split
  next hp=>
    obtain ⟨a,b,minor,det⟩:=choosePair D.T D.P D.prime (fun i hi=>(hs i hi).1)
        (fun i hi=>(hs i hi).2.2)
    obtain ⟨V,hV,sub0,ons,rank⟩:=amplify D hb k m hm fit
    have sub:=sub0.trans fit.room
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [show ranks D J k*(2*m^4)=2*(ranks D J k*m^4) by ring]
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
  next _=>
    rw [←hc,←ranks_zero D J]
    exact ranks_anti D J (Nat.zero_le _)
end
end Fro95
