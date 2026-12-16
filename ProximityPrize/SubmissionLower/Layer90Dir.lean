import ProximityPrize.SubmissionLower.Layer90DebitFin
/- Modified from gunjoh001 8991a39f (Apache-2.0) for the 69.90 directional estimate. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.Ninety
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}


open HelperBankRank (cells)
open HelperAvoidance (power debitAt)
open PadeNativeQuotient (axis)
open KoalaRect (rectComplete rectEvaluated)
open K1_14_1 (centerEval)
open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Module


namespace Dir
open K1_14_2_2_2_1 (seedDegree_mul seedDegree_le)
variable {top W:ℕ} {x:Fin 2→ℕ}

def band (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top:ℕ) (x:Fin 2→ℕ) (Q:Jet):Prop:=
  Q∈rectEvaluated Crt word s (top-1) x

def Force (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top:ℕ) (x:Fin 2→ℕ) (G:Jet):Prop:=
  ∀ (U:Fin 2→ℕ), (∀i,U i≤x i)→ ∀ W, W<top→∀P∈rectComplete Crt word s W U,
    G^power top h W ∣ centerEval P

theorem forced (hp:0<h) (small:s.U<K1.p) (ir:Irreducible f) (us:UsesSeed f)
    (all:∀Q:Jet,band Crt word s top x Q→f∣Q):Force Crt word s top x f:=by
  intro U lim W lt
  apply power_prime hp lt Crt word s U ir us small
  intro Q mem
  apply all
  unfold band
  have sl:rectEvaluated Crt word s (top-1) U≤rectEvaluated Crt word s (top-1) x:=by
    apply Submodule.span_mono
    apply Set.image_mono
    intro R hr
    exact ⟨hr.1,fun j u a e nz i=>(hr.2 j u a e nz i).trans (lim i)⟩
  exact sl mem

theorem Force.mul {A B:Jet} (left:Force Crt word s top x A)
    (right:Force Crt word s top x B) (rel:IsRelPrime A B):Force Crt word s top x (A*B):=by
  intro U lim W lt P mem
  rw [mul_pow]
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  exact rel.pow_left.pow_right.mul_dvd (left U lim W lt P mem) (right U lim W lt P mem)

def moving (P:Jet) (Crt:CRTLift D) (word:K1.I→L) (s:Shape) (top:ℕ) (x:Fin 2→ℕ):Stock P where
  forced G:=Force Crt word s top x G ∧ (G=1∨(G≠0 ∧ 0<G.natDegree ∧ 0<seedDegree G))
  unit:=⟨fun _ _ _ _ _ _=>by simp,Or.inl rfl⟩
  join:=by
    let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
    let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
    let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
    intro G f gd fd ir nf gf ff
    have cp:IsRelPrime G f:=(ir.isRelPrime_iff_not_dvd.mpr nf).symm
    refine ⟨gf.1.mul ff.1 cp,Or.inr ?_⟩
    obtain ⟨fn,sl,sd⟩:=ff.2.resolve_left (fun e=>ir.not_isUnit (e ▸ isUnit_one))
    have gn:G≠0:=fun e=>nf (e ▸ dvd_zero _)
    rw [natDegree_mul gn fn,seedDegree_mul gn fn]
    exact ⟨mul_ne_zero gn fn,by omega,by omega⟩

theorem moving_test (hp:0<h) (small:s.U<K1.p):
    Stage.Test P (moving P Crt word s top x) (band Crt word s top x):=by
  intro f ir fd us sl all
  refine ⟨forced hp small ir us all,Or.inr ⟨ir.ne_zero,sl,?_⟩⟩
  obtain ⟨j,i,ne⟩:=us
  exact ne.trans_le ((seedDegree_le ..).mp le_rfl j i)


theorem power_add {top n h z W:ℕ} (pos:0<h)
    (room:2*h*z≤n) (wt:W<top) (eq:top=n-2*h*z):
    power n h W=power top h W+z:=by
  unfold power
  have hn:n-1-W=top-1-W+2*h*z:=by omega
  rw [hn,Nat.add_mul_div_left _ _ (by omega:0<2*h),add_assoc]

theorem same {s:Shape} {q r:ℕ} (pos:0<h) (rh:1≤r) (low:r≤q)
    (lt:W<ceiling s q h):
    power (ceiling s r h) h W=power (ceiling s q h) h W + (q-r):=by
  have key:2*h*(q-1)=2*h*(r-1)+2*h*(q-r):=by
    rw [←Nat.mul_add,show r-1+(q-r)=q-1 by omega]
  have eq:ceiling s q h=ceiling s r h-2*h*(q-r):=by
    unfold ceiling cutoffCount
    rw [key,Nat.sub_sub]
  exact power_add pos (by omega) lt eq

variable {G E:Jet} {q0:ℕ} {u:Bank} {e g:Point} {v:ℕ}
structure Given (P:Jet) (Crt:CRTLift D) (word:K1.I→L)
    (u:Bank) (x:Fin 2→ℕ) (q0:ℕ) (e:Point) (E:Jet) :Prop where
  good:P3_7_1.BankOK u.base
  lo:2390≤h
  hi:h≤2619
  old:0<q0
  en:E≠0
  rel:IsRelPrime E P
  bound:Above e (grade E)
  base:Force Crt word u.shape (ceiling u.shape q0 h) x E

theorem Given.block (a:Given P Crt word u x q0 e E) (low:q0≤q)
    (fit:u.Fit q) (dv:G∣P) (gn:G≠0)
    (force:Force Crt word u.shape (ceiling u.shape q h) x G)
    {i:Fin 2} {l s:ℕ} {ends:List ℕ}
    (bud:∀ z,byAxis i l s z≤x z)
    (test:Tile.Valid ⟨u,q,q0,e,g,v,l,s⟩ ends)
    (gp:Above g (grade G)) (ax:v≤axis G i):False:=by
  apply Tile.reject test a.good a.lo a.hi fit a.en gn a.bound gp ax
    (Crt:=Crt) (word:=word)
  intro W iw R mem
  change W<ceiling u.shape q h at iw
  have above:W<ceiling u.shape q0 h:=iw.trans_le
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right low 1)) _)
  have oldproof:=a.base _ bud W above R mem
  rw [same (by have:=a.lo;omega) a.old low iw] at oldproof
  have cp:IsRelPrime E G:=fun f d h=>a.rel d (h.trans dv)
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  exact cp.pow_left.pow_right.mul_dvd oldproof (force _ bud W iw R mem)

end Dir
end Layer89.Ninety
end
