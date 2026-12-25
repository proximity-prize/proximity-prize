import ProximityPrize.SubmissionBinaryLower.CpCharge60
set_option linter.all false


set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open Companion32
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private theorem nz38 (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E} {r:K[X]}
 {A:NativeAlphaData s p q R T} {c:Tag} {v w:G}
theorem height_bound (A:NativeAlphaData s p q R T) (bn:D.gj 1≠0):
 4*(height A+(A.layer.den.natDegree:ℤ))≤ ((D.gj 2).natDegree:ℤ)+(((D.gj 1).natDegree:ℤ)-2097152)-
  2*deg A.layer.next:=by
 have Mn:Ndom≠0:=by
  intro z
  have d:=locator_degree
  rw[z,natDegree_zero] at d
  omega
 have Yne:planeMap A.Y≠0 :=
  nz38 _ (alphaY_separable (c:=C A.eta) A.layer.coprime).ne_zero
 have fac:nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 have degree:=congrArg spatialDegree fac
 unfold nativeBetaCoefficient at degree
 rw[spatialDegree_div (nz38 _ (mul_ne_zero D.g2_ne_zero bn)) (nz38 _ Mn),
   spatialDegree_mul (pow_ne_zero 2 A.layer.next_ne) Yne,spatialDegree_pow A.layer.next_ne,
   spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
   natDegree_mul D.g2_ne_zero bn,locator_degree] at degree
 have ybound38:4*max A.layer.num.natDegree A.layer.den.natDegree≤ A.Y.natDegree :=
  alphaY_degree_lower (C A.eta) A.layer.num A.layer.den (natDegree_C _) A.layer.den_ne
 unfold height
 omega
private theorem high_degree (A:NativeAlphaData s p q R T):524288≤A.nu.natDegree:=by
 let U:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have right:((C A.gamma)^4*U).natDegree≤2:=by
  have t:U.natDegree≤2:=by
   have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
   have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
   simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
   exact a.trans (max_le (by decide) b)
  have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=U)
  rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d
  exact d.trans t
 have form:Ndom=A.nu^4+(C A.gamma)^4*U:=A.loc
 have d:=natDegree_add_le (A.nu^4) ((C A.gamma)^4*U)
 rw[←form,locator_degree,natDegree_pow] at d
 omega
theorem exactT (A:NativeAlphaData s p q R T) (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (large:NativeAlphaData.bound4 D s-2097152<4*spatialDegree R)
  (ts:spatialDegree T+524288 ≤ spatialDegree R):
  deg R=deg T+524288:=by
 have pair:=A.quartic_infinity Tn norm
 have exactHigh:A.nu.natDegree=524288:=by
  have hb:=high_degree A
  let U:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have right:((C A.gamma)^4*U).natDegree≤2:=by
   have t:U.natDegree≤2:=by
    have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
    have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
    simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
    exact a.trans (max_le (by decide) b)
   have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=U)
   rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d
   exact d.trans t
  have form:Ndom=A.nu^4+(C A.gamma)^4*U:=A.loc
  have hi:((C A.gamma)^4*U).natDegree<(A.nu^4).natDegree:=by rw[natDegree_pow]; omega
  have d:=natDegree_add_eq_left_of_natDegree_lt hi
  rw[←form,locator_degree,natDegree_pow] at d
  omega
 have nn:planeMap A.nu≠0:=by
  intro z
  have nu:A.nu=0:=(IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)
  rw[nu,natDegree_zero] at exactHigh
  omega
 have lo:spatialDegree R ≤ spatialDegree T+524288:=by
  by_contra! h
  have hi:spatialDegree (planeMap A.nu*T)<spatialDegree R:=by
   rw[spatialDegree_mul nn Tn,spatialDegree_algebraMap,exactHigh]
   omega
  obtain ⟨un,eq⟩:=spatialDegree_add_of_lt (mul_ne_zero nn Tn) Rn hi
  rw[add_comm] at un eq
  have low:=pair.2.resolve_left un
  omega
 exact le_antisymm lo ts
theorem height_zero
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (hp:A.P=0):height A=(max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree:=by
 obtain ⟨u,un,hd,hn,_⟩:=A.cross_zero_proportional B hp
 have mult (p:K[X]):(C u*p).natDegree=p.natDegree:=by
  by_cases h:p=0
  ·rw[h,mul_zero]
  rw[natDegree_mul (C_ne_zero.mpr un) h,natDegree_C,zero_add]
 rw[hd,hn,mult,mult]
 rfl
theorem Pass.old (j:Pass A r c v w)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):
 A.P=0→v≠0 ∧
   spatialDegree v≤c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
    ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) (spatialDegree R) ∧
   ∀ x:L,
    let o:=ord x (ext A.layer.next)
    let l:= -ord x (ext (nativeShiftedQuotient s q r))
    let a:=ord x (ext (planeMap (D.gj 2)))
    let g:=ord x (ext (planeMap A.G))
    let z:=ord x (ext (planeMap B.den))
    let H:=ord x (ext (nativeDeterminantValue p q r))
    ∃ J W:ℤ,2*J=o-l+2*z-2*a∧2*W=H-2*a ∧
     c.route.point (g-z) J W (ord x (ext R)) (ord x (ext T)) (ord x v):=by
 intro hp
 refine ⟨j.vn,by rw[←height_zero B hp];exact j.vc,?_⟩
 intro x
 obtain ⟨u,un,hd,_⟩:=A.cross_zero_proportional B hp
 have eq:ord x (ext (planeMap B.den))=ord x (ext (planeMap A.layer.den)):=by
  rw[hd,map_mul,map_mul,ord_mul x ((_root_.map_ne_zero ext).mpr (nz38 _ (C_ne_zero.mpr un)))
   ((_root_.map_ne_zero ext).mpr (nz38 _ A.layer.den_ne)),extended_constant_order,zero_add]
 dsimp only
 rw[eq]
 exact loc_old (j.atSite x) (j.same.mpr hp)
theorem distance_eq (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) (o:ℤ)
  (fo:o=deg A.layer.next+2*(A.layer.den.natDegree:ℤ))
  (dq:(q.natDegree:ℤ)=1048576+o):
  2*distance A=deg (planeMap q*nativeShiftedQuotient s q r)-2*o:=by
 have pn:=A.phi_ne r p0 p2 q2 r2 norm
 have un:=native_shifted_quotient_nonzero s p0 q r q2 r2
 rw[spatialDegree_mul (nz38 _ qn) un,spatialDegree_algebraMap,A.shifted_eq r p2 q2 r2 norm,
   spatialDegree_mul A.layer.next_ne (pow_ne_zero 2 pn),spatialDegree_pow pn]
 unfold distance
 omega
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Companion32
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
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
 rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact spatialDegree_extend jK u un
theorem collect {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<506021)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  {c:Tag} {v w:G} (j:Pass A r c v w):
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
  0≤grade c k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
   (c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (height A) (spatialDegree R))
   (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A)):=by
 let k:=nativeDeterminantValue p q r
 let u:=nativeShiftedQuotient s q r
 let a:=planeMap (D.gj 2)
 let Φ:=ext (A.secondPhi B)
 let pΦ:=(ratModel Φ).denom.roots.toFinset
 let S₁:=support (ext k)∪support (ext u)
 let S₂:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let lead:=((D.gj 2).map jK).roots.toFinset
 let S₃:=(pΦ∪alphaThreeSites D)∪((orderOneSites D∪lead)∪support (ext A.layer.next))
 let den:=planeMap A.layer.den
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
 have asum:=sum_extension a (nz _ D.g2_ne_zero) set ca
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
 have bs:(∑ x∈set,b x)=(D.n1:ℤ):=sum_one_credit D set (Finset.subset_union_left.trans co)
 have ls:=sum_extension A.layer.next A.layer.next_ne _ cl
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
  have h:=sum_extension den (nz _ A.layer.den_ne) set cd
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
  exact sum_extension A.P h set cp
 have row (x:L) (_:x∈set):
   0≤grade c (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
    (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
    (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w):=by
  obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
  rw[pn]
  exact charge rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j)
 have cost:=Finset.sum_nonneg row
 have form:=grade_total c set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
    (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
    (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
    (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
 rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw] at cost
 exact grade_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc j.lc
