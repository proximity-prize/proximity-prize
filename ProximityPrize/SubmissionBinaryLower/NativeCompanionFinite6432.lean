import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2800000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
attribute [local irreducible] Ndom
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem sum_extension (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact spatialDegree_extend jK u un
theorem total {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<480221)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  let k:=spatialDegree (nativeDeterminantValue p q r)-4*(D.n3:ℤ)
  let l:= -spatialDegree (nativeShiftedQuotient s q r)
  let pole:ℤ:=A.secondPhiPoleDegree B
  let i:ℤ:=(D.n0+D.n1:ℕ)
  let a:ℤ:=(D.gj 2).natDegree
  let d:=spatialDegree B.next
  let o:=spatialDegree A.layer.next
  let b:ℤ:=D.n1
  let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  let y:ℤ:=A.layer.den.natDegree
  let u:ℤ:=max B.num.natDegree B.den.natDegree
  (A.P≠0→0≤6*k-4*l-2*pole+a+11*d-4*o-z+28*i-6*b+3*spatialDegree A.P) ∧
  (A.P=0 →
   0≤15*k-20*pole+3*a+6*d+2*o-z+50*i-2*b∧z≤o-d+i ∧
   ∃ (t:Route) (aux:Bool), ∀ flag:Bool,(0≤score flag t k l pole a d o z i b y
    (t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (u-y) (spatialDegree R)) ((B6407H16Total.nativeExceptional D:ℤ)+D.n3) (spatialDegree R) (D.n3:ℤ) ∧
    0≤bonus43 flag t k l pole a d z i b y
    (t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (u-y) (spatialDegree R)) D.n3 (spatialDegree R) (spatialDegree T)) ∧
    0≤extra53 aux t k l pole a d o z i b y (spatialDegree R) D.n3
     (t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (u-y) (spatialDegree R))
     (secondCap53 aux ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T))):=by
 obtain ⟨t,v,hv⟩:
  ∃ (t:Route) (v:G),A.P=0→v≠0 ∧
   spatialDegree v≤t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
    ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) (spatialDegree R) ∧
   ∀ x:L,
    let o:=ord x (ext A.layer.next)
    let l:= -ord x (ext (nativeShiftedQuotient s q r))
    let a:=ord x (ext (planeMap (D.gj 2)))
    let g:=ord x (ext (planeMap A.G))
    let z:=ord x (ext (planeMap B.den))
    let H:=ord x (ext (nativeDeterminantValue p q r))
    ∃ J W:ℤ,2*J=o-l+2*z-2*a∧2*W=H-2*a ∧
     t.point (g-z) J W (ord x (ext R)) (ord x (ext T)) (ord x v):=by
  by_cases hp:A.P=0
  ·obtain ⟨t,v,pr⟩:=normalized A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm hp
   exact ⟨t,v,fun _=> pr⟩
  ·exact ⟨.even,1,fun h=> False.elim (hp h)⟩
 obtain ⟨aux,w,wn,wcap,wpoint⟩:=ratio53 A Rn Tn norm t (by
  intro hp ht x
  subst t
  obtain ⟨J,W,_,_,pt⟩:=(hv hp).2.2 x
  exact pt.1)
 let k:=nativeDeterminantValue p q r
 let u:=nativeShiftedQuotient s q r
 let a:=planeMap (D.gj 2)
 let Φ:=ext (A.secondPhi B)
 let pΦ:=(ratModel Φ).denom.roots.toFinset
 let S₁:=support (ext k)∪support (ext u)
 let S₂:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let lead:=((D.gj 2).map jK).roots.toFinset
 let S₃:=(pΦ∪alphaThreeSites D)∪((orderOneSites D∪lead)∪support (ext A.layer.next))
 let den:=planeMap B.den
 let S₄:=support (ext den)∪(support v∪((support (ext R)∪support (ext T))∪support w))
 let set:=(S₁∪S₂)∪(S₃∪S₄)
 have ck:support (ext k)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cu:support (ext u)⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cf:support (ext B.next)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
 have cp:support (ext A.P)⊆set:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have ca:support (ext a)⊆set:=Finset.subset_union_right.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have cd:support (ext den)⊆set:=Finset.subset_union_left.trans c₄
 have cv:support v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
 have crt:support (ext R)∪support (ext T)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
 have cw:support w⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
 have cr:support (ext R)⊆set:=Finset.subset_union_left.trans crt
 have tsT:=sum_extension T Tn set (Finset.subset_union_right.trans crt)
 have rs:=sum_extension R Rn set cr
 have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
 have cc:alphaThreeSites D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃)
 have co:orderOneSites D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃)
 have cl:support (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃)
 have ks:=sum_extension k (native_determinant_nonzero s p q r p2 q2 r2) set ck
 have us:=sum_extension u (native_shifted_quotient_nonzero s p0 q r q2 r2) set cu
 have fs:=sum_extension B.next B.next_ne set cf
 have ts:=sum_neg_ord_eq_denom_degree Φ set ct
 have three:=sum_three_credit D cap set cc
 have slots:=sum_allowance_le D set
 have point (x:L):=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x
 have asum:=sum_extension a (nz _ D.g2_ne_zero) set ca
 have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only [a] at asum
  rw [spatialDegree_algebraMap] at asum
  exact asum
 let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
   (Finset.subset_union_right.trans co)
  unfold z
  rw [h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [odd,a]
  rw [extended_polynomial_order];omega
 let b:=orderOneCredit D
 have bs:(∑ x∈set,b x)=(D.n1:ℤ):=sum_one_credit D set (Finset.subset_union_left.trans co)
 have ls:=sum_extension A.layer.next A.layer.next_ne _ cl
 let pole (x:L):=((-ord x Φ).toNat:ℤ)
 have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
  dsimp only [pole]
  rw [← Nat.cast_sum,ts]
  rfl
 have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only [pole];omega
 let val (x:L):=ord x (ext k)-4*alphaThreeCredit D x
 have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
  dsimp only [val]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
 refine ⟨?_,?_⟩
 ·intro Pn
  have ps:=sum_extension A.P Pn _ cp
  have row (x:L) (_:x∈set):
    0≤6*val x-4*(-ord x (ext u))-2*pole x+ord x (ext a)+11*ord x (ext B.next)-
     4*ord x (ext A.layer.next)-odd x+28*squarePolarAllowance D x-6*b x+3*ord x (ext A.P):=by
   rw [pn]
   exact (point x).1 Pn
  have total:=Finset.sum_nonneg row
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
   ← Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ps] at total
  change 0≤6*(spatialDegree k-4*(D.n3:ℤ))-4*(-spatialDegree u)-2*(A.secondPhiPoleDegree B:ℤ)+
   ((D.gj 2).natDegree:ℤ)+11*spatialDegree B.next-4*spatialDegree A.layer.next-z+
   28*((D.n0+D.n1:ℕ):ℤ)-6*(D.n1:ℤ)+3*spatialDegree A.P
  linarith only [total,slots]
 ·intro hp
  constructor
  ·have row (x:L) (_:x∈set):
     0≤15*val x-20*pole x+3*ord x (ext a)+6*ord x (ext B.next)+
      2*ord x (ext A.layer.next)-odd x+50*squarePolarAllowance D x-2*b x:=by
    rw [pn]
    exact ((point x).2 hp).1
   have total:=Finset.sum_nonneg row
   simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    vs,zs,asum',fs,ls,osum,bs] at total
   change 0≤15*(spatialDegree k-4*(D.n3:ℤ))-20*(A.secondPhiPoleDegree B:ℤ)+
    3*((D.gj 2).natDegree:ℤ)+6*spatialDegree B.next+2*spatialDegree A.layer.next-
    z+50*((D.n0+D.n1:ℕ):ℤ)-2*(D.n1:ℤ)
   linarith only [total,slots]
  ·refine ⟨?_,?_⟩
   ·have row (x:L) (_:x∈set):
      odd x≤ord x (ext A.layer.next) - ord x (ext B.next)+squarePolarAllowance D x:=
     ((point x).2 hp).2.1
    have total:=Finset.sum_le_sum row
    rw [osum,Finset.sum_add_distrib,Finset.sum_sub_distrib,ls,fs] at total
    linarith only [total,slots]
   refine ⟨t,aux,?_⟩
   intro flag
   obtain ⟨_,bound,vpoint⟩:=hv hp
   have dv:(∑ x∈set,ord x v)=spatialDegree v:=
    sum_ord_eq_intDegree v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
   have ds:(∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ):=by
    have hs:=sum_extension den (nz _ B.den_ne) set cd
    dsimp only [den] at hs
    rw [spatialDegree_algebraMap,(A.second_phi_cross_zero B hp Φn).1] at hs
    exact hs
   refine ⟨⟨?_,?_⟩,?_⟩
   ·have row (x:L) (_:x∈set):
      0≤score flag t (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
       (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x)
       (ord x (ext den)) (ord x v) (exCredit37 D x+alphaThreeCredit D x) (ord x (ext R)) (alphaThreeCredit D x):=by
     obtain ⟨J,W,je,we,pt⟩:=vpoint x
     rw [pn]
     exact (((point x).2 hp).2.2 flag t _ J W je we pt).1.1
    have total:=Finset.sum_nonneg row
    change 0≤score flag t (spatialDegree k-4*(D.n3:ℤ)) (-spatialDegree u) (A.secondPhiPoleDegree B)
     (D.gj 2).natDegree (spatialDegree B.next) (spatialDegree A.layer.next) z
     ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (A.layer.den.natDegree:ℤ)
     (t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
      ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) (spatialDegree R))
     ((B6407H16Total.nativeExceptional D:ℤ)+D.n3) (spatialDegree R) (D.n3:ℤ)
    have ex:=exSum37 D set
    cases t <;> cases flag <;>
     simp only [score,Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      ← Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ds,dv,three,rs] at total ⊢ <;>
     linarith only [total,slots,bound,ex]
   ·have row (x:L) (_:x∈set):
      0≤bonus43 flag t (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
       (odd x) (squarePolarAllowance D x) (b x)
       (ord x (ext den)) (ord x v) (alphaThreeCredit D x) (ord x (ext R)) (ord x (ext T)):=by
     obtain ⟨J,W,je,we,pt⟩:=vpoint x
     rw [pn]
     exact (((point x).2 hp).2.2 flag t _ J W je we pt).1.2
    have total:=Finset.sum_nonneg row
    change 0≤bonus43 flag t (spatialDegree k-4*(D.n3:ℤ)) (-spatialDegree u) (A.secondPhiPoleDegree B)
     (D.gj 2).natDegree (spatialDegree B.next) z
     ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (A.layer.den.natDegree:ℤ)
     (t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
      ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) (spatialDegree R))
     D.n3 (spatialDegree R) (spatialDegree T)
    cases t <;> cases flag <;>
     simp only [bonus43,Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      ← Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ds,dv,three,rs,tsT] at total ⊢ <;>
     first | exact le_rfl | linarith only [total,slots,bound]
   ·have dw:(∑ x∈set,ord x w)=spatialDegree w:=
     sum_ord_eq_intDegree w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
    have row (x:L) (_:x∈set):
      0≤extra53 aux t (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
       (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x)
       (ord x (ext den)) (ord x (ext R)) (alphaThreeCredit D x) (ord x v) (ord x w):=by
     obtain ⟨J,W,je,we,pt⟩:=vpoint x
     rw [pn]
     exact (((point x).2 hp).2.2 flag t _ J W je we pt).2 aux _ (fun ht=>wpoint hp ht x)
    have total:=Finset.sum_nonneg row
    change 0≤extra53 aux t (spatialDegree k-4*(D.n3:ℤ)) (-spatialDegree u) (A.secondPhiPoleDegree B)
     (D.gj 2).natDegree (spatialDegree B.next) (spatialDegree A.layer.next) z
     ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (A.layer.den.natDegree:ℤ) (spatialDegree R) (D.n3:ℤ)
     (t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
      ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) (spatialDegree R))
     (secondCap53 aux ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T))
    cases t <;> cases aux <;>
     simp only [extra53,Bool.false_eq_true,ite_true,ite_false,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      ← Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ds,dv,three,rs,dw] at total ⊢ <;>
     first | exact le_rfl | linarith only [total,slots,bound,wcap]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
