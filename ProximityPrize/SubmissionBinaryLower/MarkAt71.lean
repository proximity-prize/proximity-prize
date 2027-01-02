import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false
set_option linter.all false
section ProofsMarkAt71
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
noncomputable section
open jZ ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
open NQ in
private lemma bR2(D:kA)(x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x /\
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (Hv.ulj D 1).symm
 have b:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (Hv.ulj D 2).symm
 rw[coeff_map,coeff_map,a,b]
 exact⟨rfl,rfl⟩
private lemma lb7(v:K[X])(x:K)(n:v≠0)(h:2<=v.rootMultiplicity x):
  v.eval x=0/\v.derivative.eval x=0:=by
 refine⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact(rootMultiplicity_pos z).mp (by omega)
noncomputable def cLG (D:kA):Finset L:=
 (u2S D).map
  ⟨fun i=>(algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h=>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def b2d (D:kA)(x:L):ℤ:=
 if x∈cLG D then 1 else 0
lemma fym(S:Finset L):
  ((∑ x∈S,b2d D x:ℤ):ℚ)<=pU A B r 22:=by
 unfold b2d
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have a:S.filter (·∈cLG D)⊆cLG D:=
  fun _ h=>(Finset.mem_filter.mp h).2
 have b:=Finset.card_le_card a
 have c:(cLG D).card=(u2S D).card:=by
  rw[cLG,Finset.card_map]
 rw[c] at b
 change _<=((u2S D).card:ℚ)
 exact_mod_cast b
private lemma jRu{n:TerminalPointNumbers}(p:aaH .one n)
 (v:n.determinantRoot=6)
 (x:2*n.terminalDenominator+n.finalSource=7)
 (y:n.secondNumerator-n.firstDirection=13)
 (u:n.secondNumerator=8)(t:n.leading=4):n.middle<0:=by
 have A:n.firstCoefficient+2*n.crossPolynomial=7:=by
  have h:=p.second_factor
  have z:=p.D_eq
  omega
 have c:=p.aJQ
 have Di:=p.Di
 have m:=p.amv
 have d:=p.determinant_lower
 have k:=p.det_eq
 have g:=p.polar_exact
 have a:=p.middle_plane
 rw[p.umD] at a
 unfold TerminalPointNumbers.HG at a
 unfold TerminalPointNumbers.GP at d g a
 simp only[oY.qW] at c d g a
 have j:n.wronskianOrder=7/\n.effectivePole=12 \/
   7<=n.wronskianOrder/\12<=n.effectivePole/\n.effectivePole=n.wronskianOrder+5:=by
  have:=p.effective_pole_nonneg
  omega
 by_contra! l
 have f:=p.first_factor
 have s:=p.first_source_simple
 have w:=p.wronskian
 have o:=p.cross_low
 have q:=p.first_denominator_nonneg
 have r:=p.second_denominator_nonneg
 have b:=p.second_factor
 have e:=p.second_source_simple
 omega
lemma cMQ(data:A.OR B r)(b:aeF A r)(x:L)
  (v:TN D x=1)(C:ord x (ext A.adO)=6)
  (G:2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B))=7)
  (I:ord x (ext (ji (A.tA B)))-ord x (ext R)=13)
  (y:ord x (ext (ji (A.tA B)))=8)
  (o:ord x (ext (ji (D.gj 2)))=4):1<=b2d D x:=by
 have z:x∈ui8 D:=by by_contra k;simp[TN,k] at v
 obtain⟨i,hi,ix⟩:=Finset.mem_map.mp z
 have one:=(Finset.mem_filter.mp hi).2
 have c:x=(algebraMap K L) (BinaryIRSProfile.domain i):=ix.symm
 have e:ax8 D x .one:=.one i c one
 obtain⟨m,pr⟩:=data.alx b.p0 b.bn b.qn b.p2 b.q2 b.r2
  b.Tn b.norm b.width b.cap b.aij x e
 have d:=jRu pr C G I y o
 have q:=e.aiF.1
 change ord x (ext (ji jF))=1 at q
 change ord x (ext (ji (D.gj 1)))-ord x (ext (ji jF))<0 at d
 rw[q,c,LD,<-eq_rootMultiplicity_map (algebraMap K L).injective] at d
 have J:(D.gj 1).eval (BinaryIRSProfile.domain i)≠0:=by
  intro h
  have:0<(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=(rootMultiplicity_pos b.bn).mpr h
  omega
 rw[c,LD,<-eq_rootMultiplicity_map (algebraMap K L).injective] at o
 have j:2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by omega
 have s:=lb7 _ _ D.GV j
 have u:(D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0:=by
  rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
  exact s.1
 have k:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0:=by
  intro h
  have n:=congrArg (fun a:K[X]=>a.coeff 2) h
  rw[coeff_map,show D.f1.coeff 2=D.gj 1 from D.ukh 1,coeff_zero] at n
  exact J n
 have w:(D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).natDegree<4:=by
  have H:=(natDegree_map_le (f:=evalRingHom (BinaryIRSProfile.domain i)) (p:=D.f1)).trans D.uhq.le
  apply lt_of_le_of_ne H
  intro t
  exact leadingCoeff_ne_zero.mpr k (by rw[leadingCoeff,t];exact u)
 have g:i∈u2S D:=Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,one,k,w,(bR2 D _).2.trans s.2⟩
 have l:x∈cLG D:=Finset.mem_map.mpr ⟨i,g,c.symm⟩
 simp only[b2d,if_pos l,le_refl]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMarkAt71
section ProofsOuterAt72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
noncomputable section
open jZ ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 420000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
local notation "jK" => (algebraMap K L)
local notation (priority:=high) "X" => Polynomial.X
private lemma hWp(x:L)(a:L[X])(b:a≠0)(m:a.rootMultiplicity x=1):
 a.eval x=0/\a.derivative.eval x≠0:=by
 have h:a.eval x=0:=(rootMultiplicity_pos b).mp (by omega)
 refine⟨h,?_⟩
 obtain⟨u,hu⟩:=(dvd_iff_isRoot.mpr h:X-C x∣a)
 rw[hu,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
 intro c
 obtain⟨v,hv⟩:=(dvd_iff_isRoot.mpr c:X-C x∣u)
 have d:2<=a.rootMultiplicity x:=(le_rootMultiplicity_iff b).mpr
  ⟨v,by rw[hu,hv,sq,mul_assoc]⟩
 omega
private lemma ejf(x:L)(a b p:K[X])(d:(a.map jK).eval x=0)
 (e:(a.map jK).derivative.eval x≠0)
 (c:p^2=(a*b).derivative)(f:(p.map jK).eval x=0):
 (b.map jK).eval x=0:=by
 have h:=congrArg (fun g:K[X]=>(g.map jK).eval x) c
 rw[Polynomial.map_pow,<-derivative_map,Polynomial.map_mul,derivative_mul,eval_pow,f,zero_pow (by decide),
    eval_add,eval_mul,eval_mul,d,zero_mul,add_zero] at h
 exact(mul_eq_zero.mp h.symm).resolve_left e
private lemma l2U{n:TerminalPointNumbers}(p:aaH .exterior n)
 (j:2*n.terminalDenominator+n.finalSource=6)
 (h:n.secondNumerator=8):n.wronskianOrder=6:=by
 have g:=p.coprime_second
 have c:0<=n.firstCoefficient:=by simpa [oY.qW] using p.uiX
 have d:=p.D_eq
 have e:=p.second_factor
 have f:=p.wronskian
 have s:=p.first_denominator_nonneg
 have a:=p.cross_low
 have b:=p.cross_upper_first
 omega
lemma l8q(data:A.OR B r)(a:aeF A r)(x:L)
  (G:ord x (ext A.adO)=7)
  (I:2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B))=6)
  (C:ord x (ext (A.Rq B))=0)
  (s:ord x (ext (ji (A.tA B)))=8)
  (o:ord x (ext (ji (D.gj 2)))=1):
  (¬ ∃ i:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain i)) /\
  ((D.gj 2).map jK).eval x=0/\((D.gj 2).map jK).derivative.eval x≠0 /\
  ((D.gj 1).map jK).eval x=0/\((D.gj 0).map jK).eval x=0:=by
 obtain⟨kind,Sp⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x Sp
 have l:kind.isNode≠1:=by
  intro g
  have v:=pr.originY1 g
  change ord x (ext (A.Rq B))=(if 0<ord x (ext (ji (A.tA B))) then 1 else 0) at v
  clear*-v C s;omega
 cases Sp<;>try exact False.elim (l rfl)
 rename_i c
 have H:ord x (ext (ji q))=6:=l2U pr I s
 have b:(q.map jK).eval x=0:=by
  rw[LD] at H
  exact(rootMultiplicity_pos (map_ne_zero a.qn)).mp (by omega)
 have d:(p.map jK).eval x=0:=by
  have f:ord x (ext (PE p q r))=2*ord x (ext A.adO):=pr.det_eq
  have k:ext (ji jF)≠0:=by
   apply(_root_.map_ne_zero _).mpr
   have M:jF≠0:=fun h=>by have t:=Hv.UZ;rw[h,natDegree_zero] at t;omega
   exact fun e=>M ((IsFractionRing.injective K[X] E) (by simpa [ji] using e))
  have J:ext A.adO≠0:=(_root_.map_ne_zero _).mpr data.root_ne
  have y:ext (PE p q r)≠0:=by rw[data.det,map_pow];exact pow_ne_zero _ J
  let u:=p^2+q*r
  have g:ext (ji u)=ext (PE p q r)*(ext (ji jF))^2:=by
   unfold u PE
   rw[map_div₀,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ k)]
   simp only[map_add,map_pow,map_mul]
  have n:0<ord x (ext (ji u)):=by
   rw[g,sC x y (pow_ne_zero _ k),tI x k,f,G,usX x c]
   norm_num
  rw[LD] at n
  have w:0<(u.map jK).rootMultiplicity x:=by omega
  have N:u.map jK≠0:=fun z=>by rw[z,rootMultiplicity_zero] at w;omega
  have j:(u.map jK).eval x=0:=(rootMultiplicity_pos N).mp w
  unfold u at j
  rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,eval_add,eval_mul,eval_pow,b,zero_mul,add_zero] at j
  exact sq_eq_zero_iff.mp j
 rw[LD] at o
 obtain⟨az,ad⟩:=hWp x ((D.gj 2).map jK) (map_ne_zero D.GV) (by exact_mod_cast o)
 exact⟨c,az,ad,ejf x (D.gj 2) (D.gj 1) q az ad a.q2 b,ejf x (D.gj 2) (D.gj 0) p az ad a.p2 d⟩
noncomputable def aIU (D:kA)(x:L):ℤ:=
 if x∈uiU.aC2 D then 1 else 0
lemma cp0(S:Finset L):
  ((∑ x∈S,aIU D x:ℤ):ℚ)<=pU A B r 25:=by
 unfold aIU
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have a:S.filter (·∈uiU.aC2 D)⊆uiU.aC2 D:=fun _ h=>(Finset.mem_filter.mp h).2
 have b:=Finset.card_le_card a
 change _<=((uiU.aC2 D).card:ℚ)
 exact_mod_cast b
lemma cpt(data:A.OR B r)(a:aeF A r)(x:L)
  (f:ord x (ext A.adO)=7)
  (g:2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B))=6)
  (c:ord x (ext (A.Rq B))=0)
  (d:ord x (ext (ji (A.tA B)))=8)
  (b:ord x (ext (ji (D.gj 2)))=1):1<=aIU D x:=by
 obtain⟨away,az,ad,bz,cz⟩:=l8q data a x f g c d b
 have e:x∈uiU.aC2 D:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
   ((mem_roots (map_ne_zero D.GV)).mpr az),away,ad,bz,cz⟩
 unfold aIU;rw[if_pos e]
private lemma iXu{n:TerminalPointNumbers}(p:aaH .exterior n)
 (j:2*n.terminalDenominator+n.finalSource<16/\0<2*n.terminalDenominator+n.finalSource)
 (h:n.secondNumerator=8):0<n.wronskianOrder:=by
 have g:=p.coprime_second
 have c:0<=n.firstCoefficient:=by simpa [oY.qW] using p.uiX
 have d:=p.D_eq
 have e:=p.second_factor
 have f:=p.wronskian
 have s:=p.first_denominator_nonneg
 have a:=p.cross_low
 have b:=p.cross_upper_first
 omega
lemma iNO(data:A.OR B r)(a:aeF A r)(x:L)
  (N:0<ord x (ext A.adO))
  (H:2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B))<16/\0<2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B)))
  (C:ord x (ext (A.Rq B))=0)
  (s:ord x (ext (ji (A.tA B)))=8)
  (o:ord x (ext (ji (D.gj 2)))=1):
  (¬ ∃ i:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain i)) /\
  ((D.gj 2).map jK).eval x=0/\((D.gj 2).map jK).derivative.eval x≠0 /\
  ((D.gj 1).map jK).eval x=0/\((D.gj 0).map jK).eval x=0:=by
 obtain⟨kind,Sp⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x Sp
 have l:kind.isNode≠1:=by
  intro g
  have v:=pr.originY1 g
  change ord x (ext (A.Rq B))=(if 0<ord x (ext (ji (A.tA B))) then 1 else 0) at v
  clear*-v C s;omega
 cases Sp<;>try exact False.elim (l rfl)
 rename_i c
 have G:0<ord x (ext (ji q)):=iXu pr H s
 have b:(q.map jK).eval x=0:=by
  rw[LD] at G
  exact(rootMultiplicity_pos (map_ne_zero a.qn)).mp (by omega)
 have d:(p.map jK).eval x=0:=by
  have f:ord x (ext (PE p q r))=2*ord x (ext A.adO):=pr.det_eq
  have k:ext (ji jF)≠0:=by
   apply(_root_.map_ne_zero _).mpr
   have J:jF≠0:=fun h=>by have t:=Hv.UZ;rw[h,natDegree_zero] at t;omega
   exact fun e=>J ((IsFractionRing.injective K[X] E) (by simpa [ji] using e))
  have I:ext A.adO≠0:=(_root_.map_ne_zero _).mpr data.root_ne
  have y:ext (PE p q r)≠0:=by rw[data.det,map_pow];exact pow_ne_zero _ I
  let u:=p^2+q*r
  have g:ext (ji u)=ext (PE p q r)*(ext (ji jF))^2:=by
   unfold u PE
   rw[map_div₀,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ k)]
   simp only[map_add,map_pow,map_mul]
  have n:0<ord x (ext (ji u)):=by
   rw[g,sC x y (pow_ne_zero _ k),tI x k,f,usX x c]
   norm_num
<;>omega
  rw[LD] at n
  have w:0<(u.map jK).rootMultiplicity x:=by omega
  have M:u.map jK≠0:=fun z=>by rw[z,rootMultiplicity_zero] at w;omega
  have j:(u.map jK).eval x=0:=(rootMultiplicity_pos M).mp w
  unfold u at j
  rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,eval_add,eval_mul,eval_pow,b,zero_mul,add_zero] at j
  exact sq_eq_zero_iff.mp j
 rw[LD] at o
 obtain⟨az,ad⟩:=hWp x ((D.gj 2).map jK) (map_ne_zero D.GV) (by exact_mod_cast o)
 exact⟨c,az,ad,ejf x (D.gj 2) (D.gj 1) q az ad a.q2 b,ejf x (D.gj 2) (D.gj 0) p az ad a.p2 d⟩
lemma dDo(data:A.OR B r)(a:aeF A r)(x:L)
  (f:0<ord x (ext A.adO))
  (g:2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B))<16/\0<2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B)))
  (c:ord x (ext (A.Rq B))=0)
  (d:ord x (ext (ji (A.tA B)))=8)
  (b:ord x (ext (ji (D.gj 2)))=1):1<=aIU D x:=by
 obtain⟨away,az,ad,bz,cz⟩:=iNO data a x f g c d b
 have e:x∈uiU.aC2 D:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
   ((mem_roots (map_ne_zero D.GV)).mpr az),away,ad,bz,cz⟩
 unfold aIU;rw[if_pos e]
