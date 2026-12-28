import ProximityPrize.SubmissionBinaryLower.BinPack20
import ProximityPrize.SubmissionBinaryLower.PDCNative47
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
section
namespace ProximityPrize.SubmissionBinaryLower.ufC
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
section CharTwoHasse
variable {F:Type*} [Field F] [CharP F 2]
theorem uCNV (M J E source:F[X]) (j i:ℕ)
  (hlin: ∀ n:ℕ,M.coeff n≠0 → ∃ r:ℕ,n=2^r)
  (hloc:J^(2^(j+2))=M*E^(2^(j+2))+source)
  (lower:2*2^j+4*(2^j*E.natDegree)≤source.natDegree):
  4*(2^j*(hasseD i J E).natDegree)+2*2^j≤4*(2^j*E.natDegree)+source.natDegree:=by
 let ℓ:=2^(j+2)
 by_cases hi:i=0
 ·subst i
  have zero:hasseD 0 J E=0:=by
   simp only[hasseD,hasseDeriv_zero,LinearMap.id_apply,mul_comm J E]
   linear_combination (E*J)*CharTwo.two_eq_zero (R:=F[X])
  rw[zero,natDegree_zero]
  omega
 have hℓ:ℓ=4*2^j:=by unfold ℓ;rw[pow_add];ring
 have hid:=uAAy M J E source (j+2) i hloc
 change (hasseD i J E)^ℓ=_ at hid
 have hdeg_lhs:((hasseD i J E)^ℓ).natDegree=ℓ*(hasseD i J E).natDegree:=
  natDegree_pow _ _

 have hden:2*2^j+ℓ*E.natDegree≤source.natDegree:=by rw[hℓ,mul_assoc];exact lower
 let b:=ℓ*E.natDegree+source.natDegree-2*2^j
 have hdeg1:(E^ℓ*hasseDeriv (i*ℓ) source).natDegree≤b:=by
  have ub:=uAGd (i*ℓ) source
  have step:ℓ≤ i*ℓ:=Nat.le_mul_of_pos_left _ (by omega)
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow]
  unfold b
  omega
 have hdeg2:((hasseDeriv i E)^ℓ*source).natDegree≤b:=by
  by_cases small:E.natDegree< i
  ·rw[hasseDeriv_eq_zero_of_lt_natDegree _ _ small,zero_pow (by unfold ℓ;positivity),zero_mul,natDegree_zero]
   exact Nat.zero_le _
  have ub:=uAGd i E
  have step:=Nat.mul_le_mul_left ℓ (show (hasseDeriv i E).natDegree+1≤E.natDegree by omega)
  rw[Nat.mul_add,Nat.mul_one] at step
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow]
  unfold b
  omega
 have hdeg_sum:
   (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    ℓ*E.natDegree:=by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk1:1≤k:=(Finset.mem_Icc.mp hk).1
  have hpos:0<k*ℓ:=Nat.mul_pos (by omega) (by positivity)
  have hM0:=u2G M hlin (k*ℓ) hpos
  calc
   (hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree
    ≤ (hasseDeriv (k*ℓ) M).natDegree+((hasseDeriv (i-k) E)^ℓ).natDegree:=natDegree_mul_le
   _≤0+ℓ*(hasseDeriv (i-k) E).natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_right hM0 _
   _≤ℓ*E.natDegree:=by
     rw[zero_add];exact Nat.mul_le_mul_left ℓ (natDegree_hasseDeriv_le _ E)
 have hdeg3:
   (E^ℓ * ∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree ≤
    2*(ℓ*E.natDegree):=by
  calc
   _≤(E^ℓ).natDegree +
      (∑ k∈Finset.Icc 1 i,hasseDeriv (k*ℓ) M*(hasseDeriv (i-k) E)^ℓ).natDegree:=
     natDegree_mul_le
   _≤ℓ*E.natDegree+ℓ*E.natDegree:=by
     rw[natDegree_pow];exact Nat.add_le_add_left hdeg_sum _
   _=2*(ℓ*E.natDegree):=by ring
 have htot:((hasseD i J E)^ℓ).natDegree≤b:=by
  rw[hid]
  refine (natDegree_add_le _ _).trans ?_
  have ha:=(natDegree_add_le (E^ℓ*hasseDeriv (i*ℓ) source)
   ((hasseDeriv i E)^ℓ*source)).trans (max_le hdeg1 hdeg2)
  exact max_le ha (hdeg3.trans (by unfold b;omega))

 have ans:ℓ*(hasseD i J E).natDegree+2*2^j≤ℓ*E.natDegree+source.natDegree:=by
  unfold b at htot
  omega
 rw[hℓ,mul_assoc,mul_assoc] at ans
 exact ans
end CharTwoHasse
section NativeSpecializations
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uBFj (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (i:ℕ)
  (lower:2*2^j+4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree):
  4*(2^j*(hasseD i J e).natDegree)+2*2^j ≤
   4*B.den.natDegree+(alphaY (C A.eta) B.num B.den).natDegree:=by
 let Y₁:=alphaY (C A.eta) B.num B.den
 let source:=(C A.gamma)^4*Y₁
 have Y_ne:Y₁≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have hpowEq:(2:ℕ)^(j+2)=2^j*4:=by rw[pow_add];rfl
 have hloc:J^(2^(j+2))=Ndom*e^(2^(j+2))+source:=by
  have loc:Ndom*B.den^4=source+(A.secondG B)^4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← hpowEq] at loc
  linear_combination -loc-source*CharTwo.two_eq_zero (R:=K[X])
 have hlin: ∀ n:ℕ,Ndom.coeff n≠0 → ∃ r:ℕ,n=2^r:=by
  have ⟨h,_⟩:=uzT 21 le_rfl
  rw[upX] at h
  exact h
 have hcap:=uCNV Ndom J e source j i hlin hloc
 have hden:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 rw[hden,← sd]
 apply hcap
 rw[sd]
 rw[hden] at lower
 exact lower
end NativeSpecializations
end ProximityPrize.SubmissionBinaryLower.ufC
end
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open FifthJet.Trial
def ubM:Spec:=⟨-15,0,0,-11,-9,-10,-2,30,-10,-3,0,-13,-2,-3,-12,-15,-6,false,6,5⟩
variable {m b ν y z H G L h K r w a i:ℤ}
theorem uASo (tab:utW m z b ν y) (lo:min 0 b≤ν) :
  utW m z b (min 0 b) y:=by
 obtain ⟨a,b0,c,d⟩:=tab
 refine ⟨a,b0,fun h => ?_,fun h => by have:=d h; omega⟩
 obtain ⟨l,r,s,t,u,v,w,f,g,_⟩:=c h
 exact ⟨l,r,s,t,u,v,w,f,g,by omega⟩
theorem uAG0 (hm:1≤ m) (hb:0≤ b) (hn:0≤ν)
  (p:utW m z b ν y):Info ubM m b ν y z:=by
 obtain ⟨_,_,simple,multi⟩:=p
 have rest:2≤ m → -6+5*ν≤ y:=by intro h; have:=multi h; omega
 have floor : -15≤y:=by
  rcases eq_or_lt_of_le hm with h|h
  ·have:=(simple h.symm).1; omega
  ·have:=rest (by omega); omega
 constructor<;>(try simp only[ubM])<;>try omega
 all_goals try exact Or.inl trivial
 all_goals
  intro h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,hZ⟩:=simple h
  first | omega | (intro hh; exact ⟨h7 hh,trivial⟩)
def udL (H t L xT yT:ℤ):Prop :=
 (t=0∧0≤ L∧0≤ xT∧0≤ yT)∨(H≤4*t ∧ -9*(4*t)≤ yT)∨((4*t= -H∨4*t≤ -2*H)∧11*(4*t)≤ yT)
theorem uAYA (t:ℤ) (hH:16≤ H) (hz:0≤ z) (hd:H∣z) (hb:H*b=4*(z+t))
  (hL0:b%2=0 → 0≤L) (hh4:4∣b → 0≤ h)
  (p:utW (0/H) (z/H) b (min 0 b) y):udL H t L (H*h) (H*y):=by
 obtain ⟨s,rfl⟩:=hd
 have hn:0≤ s:=by by_contra! h; nlinarith
 rw[Int.zero_ediv,Int.mul_ediv_cancel_left s (by omega:H≠0)] at p
 let v:=b-4*s
 have hv:H*v=4*t:=by unfold v; linarith
 have big:min (-9*v) (11*v)≤y:=by
  by_cases h:s=0
  ·subst s
   have:=p.1 rfl rfl
   unfold v
   split at this<;>omega
  have h1:=p.2.1 rfl (by omega)
  unfold v
  omega
 rcases (show v=0∨1≤ v∨v≤ -1 by omega) with x|x|x
 ·have hb4:4∣b:=⟨s,by unfold v at x; omega⟩
  have hl:=hL0 (by omega)
  have hx:=hh4 hb4
  have hy:0≤ y:=by rw[x] at big; norm_num at big; omega
  rw[x,mul_zero] at hv
  exact .inl ⟨by omega,hl,mul_nonneg (by omega) hx,mul_nonneg (by omega) hy⟩
 ·have big : -9*v≤ y:=by omega
  exact .inr (.inl ⟨by nlinarith only[hH,hv,x],by nlinarith only[hH,big,hv]⟩)
 ·have big:11*v≤ y:=by omega
  have d:4*t= -H∨4*t≤ -2*H:=by
   by_cases vv:v= -1
   ·left; rw[vv] at hv; omega
   right; nlinarith only[hv,hH,(show v≤ -2 by omega)]
  exact .inr (.inr ⟨d,by nlinarith only[hH,big,hv]⟩)
def FarP45 (H t yT:ℤ):Prop :=
 (4*t≤ -H∧11*(4*t)-15*H≤ yT)∨(0≤4*t ∧ -15*H≤ yT)
theorem farP45 {t:ℤ} (hH:16≤ H) (hb:H*b=4*t)
  (hm:1≤ m) (p:utW m z b (min 0 b) y):FarP45 H t (H*y):=by
 have h : -15+11*min 0 b≤ y:=by
  rcases eq_or_lt_of_le hm with h|h
  ·have:=(p.2.2.1 h.symm).1; omega
  have:=p.2.2.2 (by omega); omega
 by_cases hn:b≤ -1
 ·have hh : -15+11*b≤ y:=by omega
  exact .inl ⟨by nlinarith only[hH,hb,hn],by nlinarith only[hH,hb,hh]⟩
 ·have hh : -15≤ y:=by omega
  exact .inr ⟨by nlinarith only[hH,hb,show 0≤ b by omega],by nlinarith only[hH,hh]⟩
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ube
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem threeSource {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hx:kind.threeCredit=1) :
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply pr.originY1
 cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢
private theorem upl {H G c:ℤ} (hH:16≤H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H≤G):4*H ≤ c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4 ≤ m:=by by_contra! h; nlinarith only[h,hg,hH]
 have mm:4 ≤ m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem upj {H b t:ℤ} (hH:16≤H) (ht:H*b=4*t)
  (le:4*t≤15*H):4*t≤14*H∨4*t=15*H:=by
 by_cases hb:b≤14
 ·left; nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
private theorem uzl {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hg:n.secondNumerator=0) (he:n.finalSource=1) :
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=ul6 pr hg
 have ha:=pr.first_numerator_nonneg
 have hc:=pr.cross_polynomial_nonneg
 have hv:=pr.wronskian
 have hD:=pr.D_eq
 have hF:=pr.second_factor
 have hE:=pr.umD
 have hi:kind.lowAllowance=0:=by
  have hh:kind.lowAllowance=0∨kind.lowAllowance=1:=by cases kind<;>decide
  rcases hh with h|h
  ·exact h
  exact (by have:=src h; omega)
 have hc1:=pr.phi_eq
 have hl:=pr.loss
 have shift:=pr.shift_cap
 have hm:=pr.middle_plane
 have low:=pr.middle_lower
 have en:=pr.effective_pole_nonneg
 unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at hm
 omega
namespace ubf
structure ValidP45 (t:ℤ) (d:Spec) (P:Weight):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
  H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0∧2≤ r∧w≤0∧(w<0 → 1-w≤ K)) →
  udL H (K-r+w) L xT yT → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → w≤ r →
  (2*G-i≤ r∨2*G+a≤ w+r) →
  (4*(K-r+w)≤ H∨(4*(K-r+w)=2*H∧0≤ L)∨3*H≤4*(K-r+w)) →
  (K-r+w<0 → a+2*G≤ K+2*w∨2*G+r-i≤2*K+2*w) →
  FarP45 H (K-r+w) yT →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c)) →
  K=r-w → 3*w≤2*r+3*i-4*v → (16∣H∧(v=1 → 2≤ r∧e=1)) → 0≤ L → -H≤ xT →
  Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → d.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ xT)∨17*H≤4*(K-r+w)) →
  (G=H → Main d H (K-r+w) L xT yT) →
  (G=H → 7*H≤4*(K-r+w) → (4*(K-r+w)=7*H ∧ -9*H≤ yT)∨8*H≤4*(K-r+w)) →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
structure ValidP50 (t:ℤ) (d:Spec) (P:Weight) (Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
  H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0∧2≤ r∧w≤0∧(w<0 → 1-w≤ K)) →
  udL H (K-r+w) L xT yT → ∀ρ:ℤ,0≤ρ → (8*K-4*w-34-31*i≤ρ∧(P.C+20*Q≤P.B → 0<8*K-4*w-34-31*i → 5*(8*K-4*w-34-31*i)-40*r+66≤3*ρ)) → 0≤ P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → w≤ r →
  (2*G-i≤ r∨2*G+a≤ w+r) →
  (4*(K-r+w)≤ H∨(4*(K-r+w)=2*H∧0≤ L)∨3*H≤4*(K-r+w)) →
  (K-r+w<0 → a+2*G≤ K+2*w∨2*G+r-i≤2*K+2*w) →
  FarP45 H (K-r+w) yT →
  0≤ P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c)) →
  K=r-w → 3*w≤2*r+3*i-4*v → (16∣H∧(v=1 → 2≤ r∧e=1)) → 0≤ L → -H≤ xT →
  Near d G H a r w i L xT yT → 0≤ P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
  (G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c)) →
  r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
  (2*H≤ G → d.rest*H≤ yT) →
  (G=2*H → 4*(K-r+w)≤9*H∨(4*(K-r+w)=10*H∧0≤ L)∨11*H≤4*(K-r+w)) →
  (G=3*H → (4*(K-r+w)≤15*H∧(4*(K-r+w)≤14*H∨4*(K-r+w)=15*H))∨(4*(K-r+w)=16*H∧0≤ L ∧ -H≤ xT)∨17*H≤4*(K-r+w)) →
  (G=H → Main d H (K-r+w) L xT yT) →
  (G=H → 7*H≤4*(K-r+w) → (4*(K-r+w)=7*H ∧ -9*H≤ yT)∨8*H≤4*(K-r+w)) →
  ∀ρ:ℤ,0≤ρ → 8*K-4*w-34-31*i≤ρ → 0≤ P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
theorem ValidP45.fee50 {t:ℤ} {d:Spec} {P:Weight} (v:ValidP45 t d P):ValidP50 t d P 0:=by
 refine ⟨?_,v.far,v.near,?_⟩
 ·intro K r w e v0 i a H c L xT yT b z q rg b0 bi so src hz hsp mo hw gap hn h3 cost ρ _ _
  simpa using v.zero q rg b0 bi so src hz hsp mo hw gap hn h3 cost
 ·intro K r w G e v0 i a H c L xT yT b z q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 h9 ρ _ _
  simpa using v.main q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 h9
end ubf
theorem ubf.uBTv {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (V:ℤ)
  (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0≤ Q) (val:ValidP50 t ubM P Q)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0≤bc) (bci:bc≤kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc≤n.resultantDirection)
  (hsp:t= -512 → n.secondDenominator=0) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  (0< G → K-r+w<0 → n.leading+2*G≤ K+2*w∨2*G+r-δ≤2*K+2*w) →
  H∣G → H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H≤Λ → (b % 2=0 → 0≤Λ) →
  -2≤h → (G=0 → 4∣b → 0≤h) → (4∣b → -1≤h) →
  (G=H → 0<b → b % 4=1 → 0≤h) →
  FifthJet.Trial.utW (G/H) (n.secondDenominator/H) b (min 0 b) S →
  (0<G → 0<n.leading+2*G-w-r → 0<G+n.firstDenominator-n.crossPolynomial →
   b=0∧∃ ν:ℤ,0<ν ∧
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)≤H*ν ∧
    H*(ν-ν % 2)≤Λ∧ν-2≤h∧(4≤ν → 3≤h) ∧
    FifthJet.Trial.utW (G/H) (n.secondDenominator/H) b ν S) →
  ∀ρ:ℤ,0≤ρ → (8*K-4*w-34-31*δ≤ρ∧(P.C+20*Q≤P.B → 0<8*K-4*w-34-31*δ → 5*(8*K-4*w-34-31*δ)-40*r+66≤3*ρ)) →
  0≤P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hfar hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 fresh hnear ρ qn qh
 let spec:=ubM
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 obtain ⟨hH,h16,_,_⟩:=H_properties j hj
 obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=uod pr
 have he:e=0∨e=1:=pr.second_source_simple
 have hi':0≤δ:=by clear * - hi; omega
 have hz:0≤n.secondDenominator:=pr.second_denominator_nonneg
 have hX : -2*H≤H*h:=by nlinarith only[hH,hh]
 have hr0:0 ≤ r:=by
  by_cases h:n.secondNumerator=0
  ·exact (ul6 pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg; clear * - this h; omega
  by_cases hd:n.secondNumerator≤n.crossPolynomial
  ·have:=(unb pr hgp hd).2.1
   clear * - this hgp hi; omega
  exact (ukb pr hgp (lt_of_not_ge hd)).2.2.1
 have hv':v+δ≤1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1; clear * - this h; omega
  clear * - h hv hi; omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
  ⟨hH,hc0,hL,hX,by clear * - he; omega,hi',by clear * - hv hv'; omega,hr0,pr.leading_nonneg,hK,hs,
   fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h => by
    rcases he with h'|h'
    ·rw[h']; exact hr0
    rw[h']; exact he1 h h',
   by unfold r e; clear * - hj; omega⟩
 have so':4*v-3*δ+bc≤2*K-w:=by
  unfold v δ K w
  linarith only[so,pr.S_eq,pr.det_eq]
 rcases hGcase with h0|hg
 ·obtain ⟨_,_,src0,hw,hn,hv3⟩:=ul6 pr h0
  rw[h0] at q fresh ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=uAYA (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) fresh
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  have src3:v=1 → e=0:=by
   intro hx
   have hY:=threeSource pr hx
   change n.secondNumerator=0 at h0
   rw[h0] at hY
   simpa [e] using hY
  exact val.zero q range bc0 bci so' src0 hz hsp mod16 hw (uzl pr h0) hn (fun h => ⟨src3 h,hv3 h⟩) zz ρ qn qh
 have gp:0<G:=by clear * - hH hg; omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have hgh:H≤G:=by clear * - hH hg; omega
 have mg:1≤ G/H:=(Int.le_ediv_iff_mul_le (by omega:0< H)).mpr (by rw[one_mul]; exact hgh)
 have hm:=upk hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=src gp
 have ve44:v=1 → e=1:=by
  intro hx
  have hY:=threeSource pr hx
  change 0< n.secondNumerator at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have far:w≤ r → (2*G-δ≤ r∨2*G+n.leading≤ w+r) →
   0≤P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py (hfar gp)
   (farP45 hH (by linarith only[hb,zz]) mg fresh)
 by_cases hcG:n.secondNumerator≤n.crossPolynomial
 ·obtain ⟨_,h2g,hw⟩:=unb pr gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp qn)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=ukb pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb; linarith only[hb]
  have h3w:3*w≤2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases hgt:2*w>r+2*δ
    ·linarith only[hshift hgt,hθ,hkw,h]
    linarith only[hgt,hkw,hK,hi',h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,hkw,hi']
  have hwit:4*(n.leading+2*G-w-r)≤H*ν∨4*G-2*(r+δ)≤H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=pr.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.uiX,pr.first_denominator_nonneg,hr,hMin]
  have hhL:0≤Λ:=hL0 (by rw[hb0]; decide)
  have hhX : -H≤H*h:=by nlinarith only[hH,hh4 (by rw[hb0]; exact dvd_zero 4)]
  have haG:G=H∨(G=2*H∧c=G)∨(3*H≤ G∧2*G≤3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH; omega,by clear * - hs' hH; omega⟩)
  have nw:=nearCost hH hGdiv hg (uAG0 mg (by omega) hν.le two) hb0 hν hwit hΛ hx hx4
  have src3:v=1 → e=1:=by
   intro hx
   have hY:=threeSource pr hx
   change 0< n.secondNumerator at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h => ⟨hv3 h,src3 h⟩⟩ hhL hhX nw) (mul_nonneg qp qn)
 by_cases hw:w ≤ r
 ·exact add_nonneg (far hw (Or.inr (by clear * - hLf; omega))) (mul_nonneg qp qn)
 obtain ⟨_,_,_,_,hcase⟩:=uwK pr (by clear * - hH hgh; omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0≤K-r+w:=by clear * - hw' hK hi; omega
  have tm:=uve hH ht hL0 hh4
  have bt:0≤b:=by by_contra! h'; nlinarith only[ht,ht0,h',hH]
  have lp:=uAG0 mg bt (by omega) fresh
  rw[min_eq_left bt] at lp
  have m2:2*H≤ G → spec.rest*H≤H*τ:=by
   intro mg
   have mt:2≤G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH; omega:0< H)).mpr mg
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H ≤ c:=by
   have m0:(G/H)%2≤1:=by clear * - hH; omega
   nlinarith only[hc,hH,m0]
  have hm':G=H∨(G=2*H∧c=G)∨(G=3*H∧2*G≤3*c)∨(4*H≤ G∧4*H≤ c∧G-H≤ c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  refine val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _ => tm.1)
   (fun _ => tm.2.imp (fun le => ⟨le,upj hH ht le⟩) id)
   (fun hq => mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ?_ ρ qn qh.1
  intro hq seven
  have bg:7≤ b:=by by_contra! h'; nlinarith only[ht,h',hH,seven]
  rcases eq_or_lt_of_le bg with b7|b8
  ·have hp:G/H=1:=by rw[hq,Int.ediv_self (by omega:H≠0)]
   have py:=(fresh.2.2.1 hp).2.2.2.2.2.2.2.2.1 b7.symm
   exact .inl ⟨by rw[←b7] at ht; omega,by nlinarith only[hH,py]⟩
  exact .inr (by nlinarith only[ht,hH,show 8≤ b by omega])
 exact False.elim (hLf bad.2.2.2.2.2.1)
end ProximityPrize.SubmissionBinaryLower.ube
end
end
