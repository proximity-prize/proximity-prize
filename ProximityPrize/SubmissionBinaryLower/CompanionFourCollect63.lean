import ProximityPrize.SubmissionBinaryLower.CompanionFourLift63
import ProximityPrize.SubmissionBinaryLower.CompanionFourActiveRow63
import ProximityPrize.SubmissionBinaryLower.CompanionFourFlatRow63
set_option Elab.async false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
set_option maxRecDepth 12500
set_option maxHeartbeats 6500000
section
open scoped Classical BigOperators
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative Companion32
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
def fourGrade63 (c:Bool) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | false => 13*k-l+5*a-3*z+43*i-8*b+2*R+T+7*v+4*w
 | true => 5*k+a+o+16*i+2*yy+4*H-T+4*v

theorem fourGrade63_total {F:Type} (c:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w:F→ℤ):
    (∑ x∈set,fourGrade63 c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
    fourGrade63 c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x):=by
  cases c<;>simp only[fourGrade63,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem fourGrade63_raise (c:Bool) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
    (r:0≤fourGrade63 c k l s a d o z i b yy P R H T v w) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀):
    0≤fourGrade63 c k l s a d o z j b yy P R H T V₀ W₀:=by
  cases c<;>simp only[fourGrade63] at *<;>omega

theorem fourCap63 {c:Bool} {k l s a d j z p b y P R v T B m:ℤ}
    (paid:0≤fourGrade63 c k l s a d j z p b y P R v T
       (Route.fourth.cap ((B-2097152)/2+2*T) m R) 0)
    (tr:R=T+524288):
    0≤52*k-4*l+20*a-12*z+172*p-32*b+8*R+4*(R-524288)+7*(B+4*R-4194304+28) ∨
    0≤5*k+a+j+16*p+2*y+4*v-(R-524288)+(B+4*R-4194304+28):=by
  have lo:4*(Route.fourth.cap ((B-2097152)/2+2*T) m R)≤B+4*R-4194304+28:=by
    simp only[Route.cap]
    omega
  cases c
  ·left
   simp only[fourGrade63] at paid
   linarith only[paid,lo,tr]
  right
  simp only[fourGrade63] at paid
  linarith only[paid,lo,tr]

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nzCollectFour63 (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def supportCollectFour63 (u:G):Finset L:=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem sum_extensionCollectFour63 (u:E) (un:u≠0) (s:Finset L) (h:supportCollectFour63 (ext u)⊆s):
    (∑ x∈s,ord x (ext u))=spatialDegree u:=by
  rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

theorem sumFour63 {D:KerD45Data} {s:KerD45Syzygy D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<501249)
    (cap: ∀ i,D.k i≤3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {v w₀:G} (j:Pass A r .four v w₀):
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
    ∃ c:Bool,0≤fourGrade63 c k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (Route.fourth.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (height A) (spatialDegree R))
     0:=by
  obtain ⟨c,w,_,wc,aux⟩:=fourNative63 A p0 qn r p2 q2 r2 Rn Tn norm j
  refine ⟨c,?_⟩
  let k:=nativeDeterminantValue p q r
  let u:=nativeShiftedQuotient s q r
  let a:=planeMap (D.gj 2)
  let Φ:=ext (A.secondPhi B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let S₁:=supportCollectFour63 (ext k)∪supportCollectFour63 (ext u)
  let S₂:=supportCollectFour63 (ext B.next)∪(supportCollectFour63 (ext A.P)∪supportCollectFour63 (ext a))
  let lead:=((D.gj 2).map jK).roots.toFinset
  let S₃:=(pΦ∪alphaThreeSites D)∪((orderOneSites D∪lead)∪supportCollectFour63 (ext A.layer.next))
  let den:=planeMap A.layer.den
  let S₄:=supportCollectFour63 (ext den)∪(supportCollectFour63 v∪((supportCollectFour63 (ext R)∪supportCollectFour63 (ext T))∪supportCollectFour63 w))
  let set:=(S₁∪S₂)∪(S₃∪S₄)
  have ck:supportCollectFour63 (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:supportCollectFour63 (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:supportCollectFour63 (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:supportCollectFour63 (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:supportCollectFour63 (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right; have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right; have cd:supportCollectFour63 (ext den)⊆set:=Finset.subset_union_left.trans c₄; have cv:supportCollectFour63 v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
  have crt:supportCollectFour63 (ext R)∪supportCollectFour63 (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cw:supportCollectFour63 w⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cr:supportCollectFour63 (ext R)⊆set:=Finset.subset_union_left.trans crt; have tsT:=sum_extensionCollectFour63 T Tn set (Finset.subset_union_right.trans crt); have rs:=sum_extensionCollectFour63 R Rn set cr; have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
  have cc:alphaThreeSites D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃); have co:orderOneSites D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃); have cl:supportCollectFour63 (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃); have ks:=sum_extensionCollectFour63 k (native_determinant_nonzero s p q r p2 q2 r2) set ck
  have us:=sum_extensionCollectFour63 u (native_shifted_quotient_nonzero s p0 q r q2 r2) set cu; have fs:=sum_extensionCollectFour63 B.next B.next_ne set cf; have ts:=sum_neg_ord_eq_denom_degree Φ set ct; have three:=sum_three_credit D cap set cc
  have slots:=sum_allowance_le D set; have asum:=sum_extensionCollectFour63 a (nzCollectFour63 _ D.g2_ne_zero) set ca
  have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at asum
   rw[spatialDegree_algebraMap] at asum
   exact asum
  let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  let odd (x:L):=ord x (ext a)%2
  have osum:(∑ x∈set,odd x)=z:=by
   have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
    (Finset.subset_union_right.trans co)
   unfold z
   rw[h,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,a]
   rw[extended_polynomial_order];omega
  let b:=orderOneCredit D
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=sum_one_credit D set (Finset.subset_union_left.trans co); have ls:=sum_extensionCollectFour63 A.layer.next A.layer.next_ne _ cl
  let pole (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[pole]
   rw[← Nat.cast_sum,ts]
   rfl
  have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only[pole];omega
  let val (x:L):=ord x (ext k)-4*alphaThreeCredit D x
  have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
  have ds:(∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ):=by
   have h:=sum_extensionCollectFour63 den (nzCollectFour63 _ A.layer.den_ne) set cd
   dsimp only[den] at h
   rwa [spatialDegree_algebraMap] at h
  have dv:(∑ x∈set,ord x v)=spatialDegree v:=
   sum_ord_eq_intDegree v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=spatialDegree w:=
   sum_ord_eq_intDegree w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have ps:(∑ x∈set,ord x (ext A.P))=spatialDegree A.P:=by
   by_cases h:A.P=0
   ·rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[spatialDegree]
   exact sum_extensionCollectFour63 A.P h set cp
  have row (x:L) (_:x∈set):
    0≤fourGrade63 c (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
   rw[pn]
   have pr:=prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
   have jet:=aux x
   cases c
   ·refine row63ka (w:=ord x w) rw₀ pr ?_
    rw[sub_add_cancel]
    exact jet
   refine row63kf (w:=ord x w) rw₀ pr ?_
   rw[sub_add_cancel]
   exact jet
  have cost:=Finset.sum_nonneg row; have form:=fourGrade63_total c set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
  rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw] at cost
  exact fourGrade63_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc wc

theorem collectFour63 {D:KerD45Data} {s:KerD45Syzygy D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<501249)
    (cap: ∀ i,D.k i≤3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w₀:G} (j:Pass A r c v w₀)
    (tr:spatialDegree R=spatialDegree T+524288)
    (hc:c=.four):
    let k:=spatialDegree (nativeDeterminantValue p q r)-4*(D.n3:ℤ)
    let l:= -spatialDegree (nativeShiftedQuotient s q r)
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let o:=spatialDegree A.layer.next
    let b:ℤ:=D.n1
    let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
    let y:ℤ:=A.layer.den.natDegree
    0≤52*k-4*l+20*a-12*z+172*i-32*b+8*(spatialDegree R)+4*((spatialDegree R)-524288)+7*((NativeAlphaData.bound4 D s)+4*(spatialDegree R)-4194304+28) ∨
    0≤5*k+a+o+16*i+2*y+4*(D.n3:ℤ)-((spatialDegree R)-524288)+((NativeAlphaData.bound4 D s)+4*(spatialDegree R)-4194304+28):=by
  subst c
  obtain ⟨flag,paid⟩:=sumFour63 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive j
  exact fourCap63 (c:=flag) paid tr

theorem collectFourScalar63 {D:KerD45Data} {s:KerD45Syzygy D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<501249)
    (cap: ∀ i,D.k i≤3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w₀:G} (j:Pass A r c v w₀)
    (tr:spatialDegree R=spatialDegree T+524288)
    {φ e:ℤ} (loss:1048576+φ-e= -spatialDegree (nativeShiftedQuotient s q r))
    (hc:c=.four):
    let k:=spatialDegree (nativeDeterminantValue p q r)-4*(D.n3:ℤ)
    let l:=1048576+φ-e
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let o:=spatialDegree A.layer.next
    let b:ℤ:=D.n1
    let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
    let y:ℤ:=A.layer.den.natDegree
    0≤52*k-4*l+20*a-12*z+172*i-32*b+8*(spatialDegree R)+4*((spatialDegree R)-524288)+7*((NativeAlphaData.bound4 D s)+4*(spatialDegree R)-4194304+28) ∨
    0≤5*k+a+o+16*i+2*y+4*(D.n3:ℤ)-((spatialDegree R)-524288)+((NativeAlphaData.bound4 D s)+4*(spatialDegree R)-4194304+28):=by
  rw[loss]
  exact collectFour63 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive j tr hc

end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
