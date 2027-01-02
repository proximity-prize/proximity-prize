import ProximityPrize.SubmissionBinaryLower.TEdgePoint70
import ProximityPrize.SubmissionBinaryLower.TMovePoint69
import ProximityPrize.SubmissionBinaryLower.TLongCaps68
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
private lemma wk{F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
  (x:F){B:FractionRing F[X]}(c:B≠0)(b:rationalDerivative B≠0)
  (e:B+1≠0)(a:ord x B=0):
  ord x (B+1)-ord x (B+1) % 2<=ord x (rationalDerivative B/B):=by
 have d:rationalDerivative (B+1)=rationalDerivative B:=by
  rw[ufR,<- map_one (algebraMap F[X] (FractionRing F[X])),
   ufU,derivative_one,map_zero,add_zero]
 rw[Xq x b c,a,sub_zero,<- d]
 have f:=ugV x e (d.symm ▸ b)
 omega
private lemma wf(data:A.OR B r)(x:L){f:EL}
  (q:rationalDerivative f≠0){l:ℕ}(C:rho data=f^(2^l))
  {d:oY}{m:ℤ}(o:aaH d (data.Em x m))
  (H:(data.Em x m).secondDenominator=0)
  (w:0<(data.Em x m).leading+2*(data.Em x m).secondNumerator -
   ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
   (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource))
  (y:0<(data.Em x m).ayf):
  let n:=data.Em x m
  ord x f=0/\f+1≠0 /\
   min (n.leading+2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
     (2*n.terminalDenominator+n.finalSource)) n.ayf <=
    ((2^l:ℕ):ℤ)*ord x (f+1):=by
 let n:=data.Em x m
 have g:f+1≠0:=by
  intro h
  have e:f=1:=(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  apply q
  rw[e,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero]
 have p:rho data+1=(f+1)^(2^l):=by rw[C,add_pow_char_pow _ _ 2 l,one_pow]
 have s:ext (apk data)≠0:=agx
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (adZ B.abU)
   (mul_ne_zero (pow_ne_zero _ (adZ (C_ne_zero.mpr A.gamma_ne))) (adZ D.GV)))
   (pow_ne_zero _ data.bYG)) data.aL9)
   (mul_ne_zero (pow_ne_zero _ data.aMX) (A.ulL B)))
 have t:ext (aQ5 A B)≠0:=agx
  (div_ne_zero (mul_ne_zero (adZ data.secondG_ne) (adZ A.lU.abU)) data.aOH)
 have v:ext (apk data)+ext (aQ5 A B)≠0:=by
  rw[<- uwA data,p]
  exact pow_ne_zero _ g
 have j:=ulG x s t v
 rw[<- uwA data,p,tI x g] at j
 have⟨oa,ob⟩:=u2r data x
 change ord x (ext (apk data))=n.secondDenominator+n.leading+
  2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
 change ord x (ext (aQ5 A B))=n.ayf at ob
 have k:ord x (ext (apk data))=n.leading+2*n.secondNumerator-
   (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource):=by
  linarith only[oa,H,o.V_eq,o.S_eq,o.det_eq]
 rw[k,ob] at j
 have G:0<ord x (f+1):=by
  have b:=lt_min w y
  have c:(0:ℤ)<((2^l:ℕ):ℤ):=by positivity
  by_contra! z
  exact(not_le_of_gt b) (j.trans (mul_nonpos_of_nonneg_of_nonpos c.le z))
 have u:(1:EL)+(f+1)=f:=by
  rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have a:=uiJ x (one_ne_zero:(1:EL)≠0) g (by simpa only[ord_one] using G)
 rw[u,ord_one] at a
 exact⟨a.2,g,j⟩
lemma eiW(data:A.OR B r)(x:L)
   {f:EL}(q:rationalDerivative f≠0)(y:rho data=f^((2:ℕ)^0))
   {d:oY}{m:ℤ}(e:aaH d (data.Em x m)):
   let s:=data.Em x m
   let i:=d.qW
   let r:=2*s.terminalDenominator+s.finalSource
   let g:=s.secondNumerator
   let w:=g-s.firstDirection
   let n:=ord x (f+1)
   ∀ c:ℤ,4*c<=s.leading->2*c<=s.middle+i ->
   0<g->r+i<2*g+3*c->w+r<s.leading+2*g ->
    ord x f=0/\0<n/\(s.leading+2*g-w-r<=n\/2*g+3*c-r-i<=2*n):=by
 intro s i r g w n c o p v H G
 have u:3*c<=s.firstCoefficient+i:=by
  have a:=e.first_factor
  have b:=e.first_source_simple
  change s.leading+s.middle=2*s.firstCoefficient+s.initialSource at a
  change s.initialSource=0\/s.initialSource=1 at b
  have C:0<=i:=by change 0<=d.qW;cases d<;>decide
  clear*-a b o p C
  omega
 have t:r=s.firstCoefficient+2*s.crossPolynomial:=by
  have a:=e.second_factor
  have b:=e.D_eq
  change s.firstCoefficient=2*s.secondCoefficient+s.finalSource at a
  change s.terminalDenominator=s.secondCoefficient+s.crossPolynomial at b
  unfold r
  omega
 have D:2*g+3*c-r-i<=2*s.ayf:=by
  have h:=e.first_denominator_nonneg
  change 0<=s.firstDenominator at h
  change 2*g+3*c-r-i<=2*(g+s.firstDenominator-s.crossPolynomial)
  clear*-u t h
  omega
 have z:=e.coprime_second.resolve_left (ne_of_gt v)
 have j:0<s.leading+2*g-w-r:=by omega
 have k:0<s.ayf:=by omega
 obtain⟨un,_,pm⟩:=wf data x q (l:=0) y e z j k
 change min (s.leading+2*g-w-r) s.ayf<=((2^0:ℕ):ℤ)*n at pm
 norm_num at pm
 refine⟨un,?_⟩
 clear*-j k pm D
 omega
set_option maxHeartbeats 180000 in
private lemma wl(data:A.OR B r)(x:L)
    {f:EL}(c:rationalDerivative f≠0)(d:rho data=f^((2:ℕ)^6))
    {a:oY}{m:ℤ}(b:aaH a (data.Em x m)):
    let s:=data.Em x m
    0<s.secondNumerator->s.crossPolynomial<s.secondNumerator ->
      0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
        (2*s.terminalDenominator+s.finalSource) ->
      ord x f=0/\ord x (f+1)-ord x (f+1)%2<=ord x (rationalDerivative f/f) /\
       min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
          (2*s.terminalDenominator+s.finalSource)) s.ayf<=64*ord x (f+1):=by
 intro s h e o
 have n:=b.coprime_second.resolve_left (ne_of_gt h)
 have j:0<s.ayf:=by
  unfold TerminalPointNumbers.ayf
  exact sub_pos.mpr (lt_of_lt_of_le e (le_add_of_nonneg_right b.first_denominator_nonneg))
 have g:f≠0:=by intro k;exact aXd data (by rw[d,k,zero_pow (by decide)])
 obtain⟨un,plus,pm⟩:=wf data x c (l:=6) d b n o j
 exact⟨un,wk x g c plus un,pm⟩
set_option maxHeartbeats 600000 in
lemma l4h(data:A.OR B r)(a:aeF A r)
   (jS c T₀:K[X])(C:um0 data jS c T₀)
   (j:ℕ)(q:9<=j)(J e:K[X])(w:J≠0)(z:e≠0)
   (o:A.tA B=J^(2^j))(l:B.den=e^(2^j))
   (f:EL)(s:rationalDerivative f≠0)(v:rho data=f^((2:ℕ)^6))(x:L):
   let g:=ord x (ext (ji (A.tA B)))
   let y:=ord x (ext (A.Rq B))
   166*ord x (ext (ji jS))+104*ord x (ext (ji c))<=
    52*ord x (ext A.adO)+52*(2*ord x (ext (A.aeo B))+y)-104*y-
    10*(g-ord x (ext R))-52*g+92*Fb D x-
    208*PA D x+52*(64*ord x (rationalDerivative f/f))+320*(if 0<g then y else 0)+(uhB D jS c x:ℤ):=by
 obtain⟨kind,site⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x site
 obtain⟨_,ai,av⟩:=site.aiF
 have t:=aWT data a j 6 (by clear*-q;omega) (.inl q) J e w z o l f s v x
 have k:=u26 data a x
 rw[ai,av] at t k
 dsimp only
 rw[ai,av]
 have G:=uAB1 data a x
 have d:=data.uso a.p0 a.bn a.qn a.p2 a.q2 a.r2 a.Tn
  a.norm a.width a.cap a.aij x site jS c pr
 have h:=data.utH a.p2 a.q2 a.r2 jS c x site pr a.bn a.qn d
 have p:=l4l (j:=j) (b:=TN D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) pr (C x m kind site pr) (Int.natCast_nonneg _) h q
  t k G (wl data x s v pr)
 dsimp only[CQ.OR.Em] at p
 exact p
set_option maxHeartbeats 180000 in
lemma l4g(data:A.OR B r)(a:aeF A r)
   (jS d T₀:K[X])(w:um0 data jS d T₀)
   (j:ℕ)(o:9<=j)(J e:K[X])(t:J≠0)(v:e≠0)
   (k:A.tA B=J^(2^j))(h:B.den=e^(2^j))
   (f:EL)(p:rationalDerivative f≠0)(s:rho data=f^((2:ℕ)^6))(x:L):
   let g:=ord x (ext (ji (A.tA B)))
   let y:=ord x (ext (A.Rq B))
   169*ord x (ext (ji jS))+106*ord x (ext (ji d))<=
    53*ord x (ext A.adO)+53*(2*ord x (ext (A.aeo B))+y)-106*y-
    10*(g-ord x (ext R))-53*g+63*Fb D x-
    212*PA D x+53*(64*ord x (rationalDerivative f/f))+142*(if 0<g then y else 0):=by
 obtain⟨kind,site⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x site
 obtain⟨_,ai,av⟩:=site.aiF
 have q:=aWT data a j 6 (by clear*-o;omega) (.inl o) J e t v k h f p s x
 have c:=u26 data a x
 rw[ai,av] at q c
 dsimp only
 rw[ai,av]
 have z:=uAB1 data a x
 have l:=l4k (j:=j) (b:=TN D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) pr (w x m kind site pr) o
  q c z (wl data x p s pr)
 dsimp only[CQ.OR.Em] at l
 exact l
set_option maxHeartbeats 180000 in
private lemma wb(data:A.OR B r)(x:L)
    {l:ℕ}{f:EL}(c:rationalDerivative f≠0)(d:rho data=f^((2:ℕ)^l))
    {a:oY}{m:ℤ}(b:aaH a (data.Em x m)):
    let s:=data.Em x m
    0<s.secondNumerator->s.crossPolynomial<s.secondNumerator ->
      0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
        (2*s.terminalDenominator+s.finalSource) ->
      ord x f=0/\ord x (f+1)-ord x (f+1)%2<=ord x (rationalDerivative f/f) /\
       min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
          (2*s.terminalDenominator+s.finalSource)) s.ayf<=(2:ℤ)^l*ord x (f+1):=by
 intro s h e o
 have n:=b.coprime_second.resolve_left (ne_of_gt h)
 have j:0<s.ayf:=by
  unfold TerminalPointNumbers.ayf
  exact sub_pos.mpr (lt_of_lt_of_le e (le_add_of_nonneg_right b.first_denominator_nonneg))
 have g:f≠0:=by intro k;exact aXd data (by rw[d,k,zero_pow (by positivity)])
 obtain⟨un,plus,pm⟩:=wf data x c (l:=l) d b n o j
 refine⟨un,wk x g c plus un,?_⟩
 simpa only[Nat.cast_pow,Nat.cast_ofNat] using pm
set_option maxHeartbeats 180000 in
lemma utD(data:A.OR B r)(a:aeF A r)
   (jS d T₀:K[X])(C:um0 data jS d T₀)
   (j l:ℕ)(rate:Kc)(paid:rate.Tt j l)(z:1<=l)(p:l+3<=j)(J e:K[X])(v:J≠0)(w:e≠0)
   (k:A.tA B=J^(2^j))(h:B.den=e^(2^j))
   (f:EL)(q:rationalDerivative f≠0)(t:rho data=f^((2:ℕ)^l))(x:L):
   let g:=ord x (ext (ji (A.tA B)))
   let y:=ord x (ext (A.Rq B))
   rate.GO (ord x (ext (ji jS))) (ord x (ext (ji d))) <=
   rate.value (ord x (ext A.adO)) (2*ord x (ext (A.aeo B))+y) y
    (g-ord x (ext R)) g (Fb D x) (PA D x)
    ((2:ℤ)^l*ord x (rationalDerivative f/f)):=by
 obtain⟨kind,site⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x site
 obtain⟨_,ai,av⟩:=site.aiF
 have s:=aWT data a j l (by clear*-p;omega) (.inl p) J e v w k h f q t x
 have c:=u26 data a x
 rw[ai,av] at s c
 dsimp only
 rw[ai,av]
 have G:=uAB1 data a x
 have o:=mm9 (j:=j) (l:=l) (b:=TN D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate paid z pr (C x m kind site pr) p
  s c G (wb data x q t pr)
 dsimp only[CQ.OR.Em] at o
 exact o
open ugh
private def wc(a:oY)(s:TerminalPointNumbers)(cash:ℤ):Prop:=
 a.isNode=1->a.qW=0->a.RO=0 ->
 s.middle=0->s.leading=1->s.determinantRoot=2 ->
 s.secondNumerator-s.firstDirection=0->s.finalSource=0 ->
 uct.aW4 s a.isNode 3->7<=cash
set_option maxHeartbeats 1500000 in
private lemma we(data:A.OR B r)(a:aeF A r)
 (jS e:K[X]){x:L}{d:oY}(b:ax8 D x d)
 {m:ℤ}(j:aaH d (data.Em x m))
 (c:rootMultiplicity x (jS.map (algebraMap K L))=0)
 (t:rootMultiplicity x (e.map (algebraMap K L))=0):
 wc d (data.Em x m) (uhB D jS e x):=by
 let n:=data.Em x m
 intro h s J I g w y q M
 have v:=uct.valid data a.bn a.qn a.p2 a.q2 b j (O:=3)
   (by rw[h,s,J];decide) (by simpa using M)
 obtain⟨me,al,_⟩:=b.aiF
 have k:ord x (ext (ji (D.gj 2)))=1:=g
 have o:ord x (ext (ji (D.gj 1)))=1:=by
  have H:ord x (ext (ji (D.gj 1)))=n.middle+d.isNode:=by
   rw[<-me];exact(sub_add_cancel _ _).symm
  rw[H,show n.middle=0 from I,h,zero_add]
 have z:ord x (ext (ji D.ResY))=11*ord x (ext (ji jF))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.bXl a.p2 a.q2 a.r2 x
 have Q:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=j.S_eq
 have G:n.determinant=2*n.determinantRoot:=j.det_eq
 rw[me,h,Q,G,LD] at z
 rw[LD] at me k o
 change n.determinantRoot=2 at w
 change n.leading=1 at g
 change n.secondNumerator-n.firstDirection=0 at y
 change n.finalSource=0 at q
 have P:(D.ResY.map (algebraMap K L)).rootMultiplicity x=28:=by clear*-z g q y w;omega
 have l:((D.gj 1).map (algebraMap K L)).rootMultiplicity x=1:=by exact_mod_cast o
 have C:((D.gj 2).map (algebraMap K L)).rootMultiplicity x=1:=by exact_mod_cast k
 have N:((jF.map (algebraMap K L)).rootMultiplicity x)=1:=by omega
 have f:7<=uct.cash D x 28 45:=by
  have p:∃u,uct.Valid D x u:=⟨3,v⟩
  have R:=Nat.find_min' p v
  rw[uct.cash,uct.bGn,l,if_pos (by decide),uct.aA0,uct.light,dif_pos p,C,l]
  split_ifs<;>omega
 apply Int.ofNat_le.mpr
 unfold uhB
 rw[c,t,al,s,N,P,ite_eq_left (show (0:ℕ)=0/\(0:ℕ)=0 from ⟨rfl,rfl⟩)]
 exact le_trans f (le_trans (le_max_right _ _) (le_max_right _ _))
set_option maxHeartbeats 1200000 in
private lemma wj{e:oY}{s:TerminalPointNumbers}{cash:ℤ}
    (k:aaH e s)(t:uct.a6e e s cash)
    (o:wc e s cash)
    (I:2<=s.determinantRoot)(M:2*s.terminalDenominator+s.finalSource=0)
    (zw:s.secondNumerator-s.firstDirection=0)(zg:s.secondNumerator=0)
    (zi:e.qW=0)(zv:e.RO=0):
    max 7 (20*s.determinantRoot-43)<=cash:=by
 have p:0<=e.isNode/\e.isNode<=1:=by cases e<;>decide
 have u:0<=s.leading/\0<=s.middle/\s.leading+s.middle<=1/\s.firstCoefficient=0 /\
     s.crossPolynomial=0/\s.finalSource=0/\s.terminalDenominator=0:=by
  have f:=k.leading_nonneg
  have j:=k.middle_lower
  have n:=k.uiX
  have d:=k.cross_polynomial_nonneg
  have c:=k.first_source_simple
  have a:=k.second_source_simple
  have h:=k.first_factor
  have g:=k.second_factor
  have m:=k.D_eq
  clear*-M zi f j n d c a h g m
  rcases c with G|G<;>rcases a with H|H<;>
   refine⟨?_,?_,?_,?_,?_,?_,?_⟩<;>omega
 have J:s.wronskianOrder=2*s.leading:=by
  have x:=k.wronskian
  have y:=k.polar_eq
  have z:=k.polar_triangle
  have A:=k.w_eq
  have B:=k.amv
  have C:=k.first_numerator_nonneg
  have D:=k.shift_triangle
  clear*-x y z A B C D zg zw u I
  omega
 have v:uct.aW4 s e.isNode (1+2*e.isNode):=by
  unfold uct.aW4
  dsimp only
  clear*-J p u zg zw
  omega
 have b:=(t _ v (by clear*-p zi zv;omega)).1
 have l:20*s.determinantRoot-43<=cash:=by
  clear*-b p zi zv u zw
  split_ifs at b<;>omega
 apply max_le _ l
 by_cases w:e.isNode=1/\s.leading=1/\s.determinantRoot=2
 ·obtain⟨hn,ha,hk⟩:=w
  apply o hn zi zv oQ ha hk zw oQ
  rwa [show 1+2*e.isNode=3 by omega] at v
 have r:=k.high_leading
 have q:=k.exception_leading
 cases e<;>simp[oY.isNode,oY.qW,oY.RO] at p zi zv w r q b ⊢<;>split_ifs at b<;>omega
private lemma wg{a:oY}{s:TerminalPointNumbers}{cash:ℤ}
  (e:aaH a s)(c:uct.a6e a s cash)
  (b:wc a s cash)
  (d:2<=s.determinantRoot)(f:2*s.terminalDenominator+s.finalSource=0)
  (zw:s.secondNumerator-s.firstDirection=0)(zg:s.secondNumerator=0)
  (zi:a.qW=0)(zv:a.RO=0):
  max 7 (20*s.determinantRoot-43)<=cash:=by
 exact wj e c b d f zw zg zi zv
namespace Kc
def bP9(a:Kc)(p:ℤ)(j l:ℕ):Prop:=
 0<=a.d/\0<=p/\4*p<=a.r+a.w /\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0->(i=1\/v=1)->e=0) ->
  (g=0->r=1->w=1->k<=1) ->
  ∀ cash:ℤ,0<=cash->8*k-4*w-34-31*i<=cash ->
  (2<=k->r=0->w=0->g=0->i=0->v=0->max 7 (20*k-43)<=cash) ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)+p*cash
end Kc
lemma jdS{c:oY}{s:TerminalPointNumbers}{j l:ℕ}(q:Kc)(p:ℤ)(rate:q.bP9 p j l)(hl:1<=l){db x dt b u n D:ℤ}
  (t:aaH c s)(mv:ukf db x dt c s)
  {cash:ℤ}(pos:0<=cash)
  (o:8*(s.determinantRoot-2*db-x)-4*(s.secondNumerator-s.firstDirection+db)-34-31*c.qW<=cash)
  (OT:db=0->x=0->uct.a6e c s cash/\wc c s cash)
  (f:db=0->0<x ->
    40*(s.determinantRoot-x)-20*(s.secondNumerator-s.firstDirection)+
      5*s.leading+5*s.finalSource-4*x-28-7*c.qW<=cash)
  (fj:l+3<=j)(G:Frame j l c.qW b c.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (M:s.secondNumerator=0->(c.qW=1\/c.RO=1)->s.finalSource=0)
  (H:s.secondNumerator=0->2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1->s.determinantRoot<=1)
  (J:0<s.secondNumerator->s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0/\n-n%2<=D/\min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.ayf<=(2:ℤ)^l*n):
  q.GO db x<=q.value s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource (s.secondNumerator-s.firstDirection) s.secondNumerator c.qW
  c.RO ((2:ℤ)^l*D)+p*(cash+2*x):=by
 have ord:=G.ord
 obtain⟨hd,hp0,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,d⟩|⟨rfl,rfl,B,m,d⟩
 ·simpa only[Kc.GO,mul_zero,add_zero] using cost G M H cash pos (by simpa using o) (wj t (OT rfl rfl).1 (OT rfl rfl).2)
 ·obtain⟨k,r,w,e⟩:=d.paid t
  have W:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ oQ
  obtain⟨z,hz⟩:=W.trans G.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have F:=G.lo
  have i:0<=D:=by omega
  have N:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) i)
  unfold Kc.GO Kc.value
  rw[d.low,d.three]
  have no:=d.noG
  rw[if_neg (by omega: ¬ 0<s.secondNumerator)]
  have O:0<=cash+2*s.leading:=by have:=t.leading_nonneg;omega
  linear_combination mul_nonneg hp0 O+N-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=d.normalize t
 have Q:0<s.secondNumerator->s.secondDenominator=0:=by
  intro h
  exact t.coprime_second.resolve_left oQ
 have so:=d.so t 0 (by cases c<;>decide) (by simp)
 have S:0<=c.qW:=by cases c<;>decide
 have U:=bWx (j:=j) (l:=l) oQ oQ (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,S⟩
   (by clear*-so d;have:=d.three;omega) G.gd G.zd
   t.second_numerator_nonneg t.second_denominator_nonneg Q t.first_denominator_nonneg
   (by clear*-ord;omega) G.lo
 obtain⟨fr,ns,sh⟩:=U (by
   intro V T lf
   have R:=J V T (by clear*-lf;omega)
   unfold TerminalPointNumbers.ayf at R
   clear*-R
   omega)
 have P:0<=dt-dt%2:=by have:=d.pos;omega
 have A:=d.pos
 have y (hk:2<=s.determinantRoot-2*dt)
    (_hr:2*s.terminalDenominator+s.finalSource-3*dt+dt%2=0)
    (hw:s.secondNumerator-s.firstDirection-dt+dt%2=0)
    (_hg:s.secondNumerator=0)(hi:c.qW=0)(_hv:(0:ℤ)=0):
    max 7 (20*(s.determinantRoot-2*dt)-43)<=cash+2*(2*dt)+4*(dt-dt%2):=by
  have pc:=f rfl (by clear*-A;omega)
  have I:=d.a
  have v:=t.second_source_simple
  apply max_le<;>clear*-pc I v hk hw hi A<;>omega
 have h:=cost fr ns sh (cash+2*(2*dt)+4*(dt-dt%2))
   oQ (by clear*-o A;omega) y
 have C:=mul_nonneg (sub_nonneg.mpr hp) P
 rw[d.three]
 unfold Kc.value at h ⊢
 unfold Kc.GO
 linear_combination h+C
set_option maxHeartbeats 500000 in
private lemma wd(data:A.OR B r)(e:aeF A r)
   (jS b:K[X])(x:L){a:oY}{m:ℤ}
   (l:ax8 D x a)
   (C:aaH a (data.Em x m))
   (w:ord x (ext (ji jS))=0)(y:0<ord x (ext (ji b))):
   let n:=data.Em x m
   let k:=ord x (ext (ji b))
   40*(n.determinantRoot-k)-20*(n.secondNumerator-n.firstDirection)+
     5*n.leading+5*n.finalSource-4*k-28-7*a.qW<=(uhB D jS b x:ℤ):=by
 let n:=data.Em x m
 let p:=(D.ResY.map (algebraMap K L)).rootMultiplicity x
 let k:=(b.map (algebraMap K L)).rootMultiplicity x
 rw[LD] at w y
 have f:(jS.map (algebraMap K L)).rootMultiplicity x=0:=by exact_mod_cast w
 have c:0<k:=by exact_mod_cast y
 have q:(p:ℤ)=11*a.isNode+8*n.determinantRoot-
     4*(n.secondNumerator-n.firstDirection)+n.leading+n.finalSource:=by
  have t:=data.bXl e.p2 e.q2 e.r2 x
  have s:=l.aiF.1
  have o:n.resultantDirection=n.determinant+n.firstDirection-n.secondNumerator:=C.S_eq
  have u:n.determinant=2*n.determinantRoot:=C.det_eq
  rw[s,LD] at t
  change (p:ℤ)=11*a.isNode+n.leading+n.finalSource+4*n.resultantDirection at t
  rw[o,u] at t
  linarith only[t]
 have z:0<=a.qW:=by cases a<;>decide
 have g:0<=a.isNode:=by cases a<;>decide
 have v:(u02 p 0 k a.qW.toNat:ℤ)<=(uhB D jS b x:ℤ):=by
  apply Int.ofNat_le.mpr
  unfold uhB
  rw[f,l.aiF.2.1]
  have j:(b.map (algebraMap K L)).rootMultiplicity x≠0:=c.ne'
  rw[if_neg (fun h=>j h.2.1)]
  exact le_trans (le_max_left _ _) (le_max_right _ _)
 have d:5*(p:ℤ)-44*(k:ℤ)-28-7*a.qW<=
    (u02 p 0 k a.qW.toNat:ℤ):=by
  unfold u02
  rw[if_neg c.ne']
  have G:=min_le_right (14*k) 28
  omega
 dsimp only
 rw[LD]
 linarith only[q,v,d,g]
set_option maxHeartbeats 600000 in
lemma ch9(data:A.OR B r)(a:aeF A r)
    (jS c T₀:K[X])(M:um0 data jS c T₀)
    (j l:ℕ)(rate:Kc)(d:ℤ)(paid:rate.bP9 d j l)(I:1<=l)(t:l+3<=j)(J e:K[X])(G:J≠0)(H:e≠0)
    (p:A.tA B=J^(2^j))(o:B.den=e^(2^j))
    (f:EL)(w:rationalDerivative f≠0)(C:rho data=f^((2:ℕ)^l))(x:L):
    let g:=ord x (ext (ji (A.tA B)))
    let y:=ord x (ext (A.Rq B))
    rate.GO (ord x (ext (ji jS))) (ord x (ext (ji c))) <=
    rate.value (ord x (ext A.adO)) (2*ord x (ext (A.aeo B))+y) y
      (g-ord x (ext R)) g (Fb D x) (PA D x)
      ((2:ℤ)^l*ord x (rationalDerivative f/f))+d*((uhB D jS c x:ℤ)+2*ord x (ext (ji c))):=by
 obtain⟨kind,site⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x site
 obtain⟨_,ai,av⟩:=site.aiF
 have z:=aWT data a j l (by clear*-t;omega) (.inl t) J e G H p o f w C x
 have h:=u26 data a x
 rw[ai,av] at z h
 dsimp only
 rw[ai,av]
 have N:=uAB1 data a x
 have k:=data.u7y a.p2 a.q2 a.r2 jS c x site pr
 have q:=jdS (j:=j) (l:=l) (b:=TN D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate d paid I pr (M x m kind site pr) (Int.natCast_nonneg _) k
  (by
   intro s v
   rw[LD] at s v
   constructor
   ·exact uct.cxB data a.bn a.qn a.p2 a.q2 a.r2 jS c site pr
     (by exact_mod_cast s) (by exact_mod_cast v)
   ·exact we data a jS c site pr (by exact_mod_cast s) (by exact_mod_cast v))
  (wd data a jS c x site pr) t
  z h N (wb data x w C pr)
 dsimp only[CQ.OR.Em] at q
 exact q
set_option maxHeartbeats 1800000 in
private lemma wh{a:oY}{s:TerminalPointNumbers}{cash:ℤ}
   (b:aaH a s)(k:uct.a6e a s cash)
   (u:6<=s.determinantRoot)(o:2*s.terminalDenominator+s.finalSource=0)
   (p:s.secondNumerator-s.firstDirection=1)(r:s.secondNumerator=0)
   (d:a.qW=1):
   20*s.determinantRoot-54<=cash:=by
 have l:a.isNode=1/\a.RO=0:=by
  cases a<;>first | decide | contradiction
 have m:s.firstCoefficient=0/\s.finalSource=0:=by
  have e:=b.uiX
  have f:=b.second_factor
  have g:=b.D_eq
  have h:=b.cross_polynomial_nonneg
  have j:=b.second_source_simple
  clear*-e f g h j d o
  omega
 have n:0<=s.leading/\-1<=s.middle/\s.leading+s.middle<=1/\0<=s.wronskianOrder:=by
  have e:=b.wronskian
  have f:=b.first_numerator_nonneg
  have g:=b.leading_nonneg
  have h:=b.middle_lower
  have j:=b.first_factor
  have q:=b.first_source_simple
  clear*-e f g h j q m d
  omega
 have t:uct.aW4 s a.isNode 1:=by
  unfold uct.aW4
  dsimp only
  clear*-n m l r p o
  omega
 have c:=(k 1 t (by clear*-d l;omega)).1
 clear*-c n m d l p
 split_ifs at c<;>omega
namespace Kc
def bON(a:Kc)(p:ℤ)(j l:ℕ):Prop:=
 0<=a.d/\0<=p/\4*p<=a.r+a.w /\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0->(i=1\/v=1)->e=0) ->
  (g=0->r=1->w=1->k<=1) ->
  ∀ cash:ℤ,0<=cash->8*k-4*w-34-31*i<=cash ->
  (2<=k->r=0->w=0->g=0->i=0->v=0->max 7 (20*k-43)<=cash) ->
  (6<=k->r=0->w=1->g=0->i=1->20*k-54<=cash) ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)+p*cash
end Kc
lemma iGF{c:oY}{s:TerminalPointNumbers}{j l:ℕ}(q:Kc)(p:ℤ)(rate:q.bON p j l)(hl:1<=l){db A dt b u n D:ℤ}
  (t:aaH c s)(mv:ukf db A dt c s)
  {cash:ℤ}(pos:0<=cash)
  (x:8*(s.determinantRoot-2*db-A)-4*(s.secondNumerator-s.firstDirection+db)-34-31*c.qW<=cash)
  (OT:db=0->A=0->uct.a6e c s cash/\wc c s cash)
  (f:db=0->0<A ->
    40*(s.determinantRoot-A)-20*(s.secondNumerator-s.firstDirection)+
      5*s.leading+5*s.finalSource-4*A-28-7*c.qW<=cash)
  (fj:l+3<=j)(H:Frame j l c.qW b c.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (N:s.secondNumerator=0->(c.qW=1\/c.RO=1)->s.finalSource=0)
  (I:s.secondNumerator=0->2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1->s.determinantRoot<=1)
  (M:0<s.secondNumerator->s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0/\n-n%2<=D/\min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.ayf<=(2:ℤ)^l*n):
  q.GO db A<=q.value s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource (s.secondNumerator-s.firstDirection) s.secondNumerator c.qW
  c.RO ((2:ℤ)^l*D)+p*(cash+2*A):=by
 have ord:=H.ord
 obtain⟨hd,hp0,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,d⟩|⟨rfl,rfl,B,m,d⟩
 ·simpa only[Kc.GO,mul_zero,add_zero] using cost H N I cash pos (by simpa using x) (wg t (OT rfl rfl).1 (OT rfl rfl).2) (wh t (OT rfl rfl).1)
 ·obtain⟨k,r,w,e⟩:=d.paid t
  have F:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ oQ
  obtain⟨z,hz⟩:=F.trans H.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have wa:=H.lo
  have hD:0<=D:=by omega
  have O:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) hD)
  unfold Kc.GO Kc.value
  rw[d.low,d.three]
  have no:=d.noG
  rw[if_neg (by omega: ¬ 0<s.secondNumerator)]
  have P:0<=cash+2*s.leading:=by have:=t.leading_nonneg;omega
  linear_combination mul_nonneg hp0 P+O-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=d.normalize t
 have R:0<s.secondNumerator->s.secondDenominator=0:=by
  intro h
  exact t.coprime_second.resolve_left oQ
 have so:=d.so t 0 (by cases c<;>decide) (by simp)
 have U:0<=c.qW:=by cases c<;>decide
 have W:=bWx (j:=j) (l:=l) oQ oQ (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,U⟩
   (by clear*-so d;have:=d.three;omega) H.gd H.zd
   t.second_numerator_nonneg t.second_denominator_nonneg R t.first_denominator_nonneg
   (by clear*-ord;omega) H.lo
 obtain⟨fr,ns,sh⟩:=W (by
   intro i V lf
   have T:=M i V (by clear*-lf;omega)
   unfold TerminalPointNumbers.ayf at T
   clear*-T
   omega)
 have Q:0<=dt-dt%2:=by have:=d.pos;omega
 have v:=d.pos
 have C (hk:2<=s.determinantRoot-2*dt)
    (_hr:2*s.terminalDenominator+s.finalSource-3*dt+dt%2=0)
    (hw:s.secondNumerator-s.firstDirection-dt+dt%2=0)
    (_hg:s.secondNumerator=0)(hi:c.qW=0)(_hv:(0:ℤ)=0):
    max 7 (20*(s.determinantRoot-2*dt)-43)<=cash+2*(2*dt)+4*(dt-dt%2):=by
  have S:=f rfl (by clear*-v;omega)
  have y:=d.a
  have o:=t.second_source_simple
  apply max_le<;>clear*-S y o hk hw hi v<;>omega
 have J (hk:6<=s.determinantRoot-2*dt)
    (_hr:2*s.terminalDenominator+s.finalSource-3*dt+dt%2=0)
    (hw:s.secondNumerator-s.firstDirection-dt+dt%2=1)
    (_hg:s.secondNumerator=0)(hi:c.qW=1):
    20*(s.determinantRoot-2*dt)-54<=cash+2*(2*dt)+4*(dt-dt%2):=by
  have S:=f rfl (by clear*-v;omega)
  have y:=d.a
  have o:=t.second_source_simple
  clear*-S y o hk hw hi v
  omega
 have h:=cost fr ns sh (cash+2*(2*dt)+4*(dt-dt%2))
   oQ (by clear*-x v;omega) C J
 have G:=mul_nonneg (sub_nonneg.mpr hp) Q
 rw[d.three]
 unfold Kc.value at h ⊢
 unfold Kc.GO
 linear_combination h+G
set_option maxHeartbeats 600000 in
lemma cdK(data:A.OR B r)(a:aeF A r)
    (jS c T₀:K[X])(M:um0 data jS c T₀)
    (j l:ℕ)(rate:Kc)(d:ℤ)(paid:rate.bON d j l)(I:1<=l)(t:l+3<=j)(J e:K[X])(G:J≠0)(H:e≠0)
    (p:A.tA B=J^(2^j))(o:B.den=e^(2^j))
    (f:EL)(w:rationalDerivative f≠0)(C:rho data=f^((2:ℕ)^l))(x:L):
    let g:=ord x (ext (ji (A.tA B)))
    let y:=ord x (ext (A.Rq B))
    rate.GO (ord x (ext (ji jS))) (ord x (ext (ji c))) <=
    rate.value (ord x (ext A.adO)) (2*ord x (ext (A.aeo B))+y) y
      (g-ord x (ext R)) g (Fb D x) (PA D x)
      ((2:ℤ)^l*ord x (rationalDerivative f/f))+d*((uhB D jS c x:ℤ)+2*ord x (ext (ji c))):=by
 obtain⟨kind,site⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x site
 obtain⟨_,ai,av⟩:=site.aiF
 have z:=aWT data a j l (by clear*-t;omega) (.inl t) J e G H p o f w C x
 have h:=u26 data a x
 rw[ai,av] at z h
 dsimp only
 rw[ai,av]
 have N:=uAB1 data a x
 have k:=data.u7y a.p2 a.q2 a.r2 jS c x site pr
 have q:=iGF (j:=j) (l:=l) (b:=TN D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate d paid I pr (M x m kind site pr) (Int.natCast_nonneg _) k
  (by
   intro s v
   rw[LD] at s v
   constructor
   ·exact uct.cxB data a.bn a.qn a.p2 a.q2 a.r2 jS c site pr
     (by exact_mod_cast s) (by exact_mod_cast v)
   ·exact we data a jS c site pr (by exact_mod_cast s) (by exact_mod_cast v))
  (wd data a jS c x site pr) t
  z h N (wb data x w C pr)
 dsimp only[CQ.OR.Em] at q
 exact q
set_option maxHeartbeats 1800000 in
private lemma wm{a:oY}{s:TerminalPointNumbers}{cash:ℤ}
   (b:aaH a s)(k:uct.a6e a s cash)
   (u:4<=s.determinantRoot)(o:2*s.terminalDenominator+s.finalSource=0)
   (p:s.secondNumerator-s.firstDirection=0)(r:s.secondNumerator=0)
   (d:a.qW=1):
   20*s.determinantRoot-64<=cash:=by
 have l:a.isNode=1/\a.RO=0:=by
  cases a<;>first | decide | contradiction
 have m:s.firstCoefficient=0/\s.finalSource=0:=by
  have e:=b.uiX
  have f:=b.second_factor
  have g:=b.D_eq
  have h:=b.cross_polynomial_nonneg
  have j:=b.second_source_simple
  clear*-e f g h j d o
  omega
 have n:0<=s.leading/\-1<=s.middle/\s.leading+s.middle<=1/\0<=s.wronskianOrder:=by
  have e:=b.wronskian
  have f:=b.first_numerator_nonneg
  have g:=b.leading_nonneg
  have h:=b.middle_lower
  have j:=b.first_factor
  have q:=b.first_source_simple
  clear*-e f g h j q m d
  omega
 have t:uct.aW4 s a.isNode 3:=by
  unfold uct.aW4
  dsimp only
  clear*-n m l r p o
  omega
 have c:=(k 3 t (by clear*-d l;omega)).1
 clear*-c n m d l p
 split_ifs at c<;>omega
namespace Kc
def eoS(a:Kc)(p:ℤ)(j l:ℕ):Prop:=
 0<=a.d/\0<=p/\4*p<=a.r+a.w /\
 ∀ {i b v k r e w g u z y n D:ℤ},
  Frame j l i b v k r e w g u z y n D ->
  (g=0->(i=1\/v=1)->e=0) ->
  (g=0->r=1->w=1->k<=1) ->
  ∀ cash:ℤ,0<=cash->8*k-4*w-34-31*i<=cash ->
  (2<=k->r=0->w=0->g=0->i=0->v=0->max 7 (20*k-43)<=cash) ->
  (6<=k->r=0->w=1->g=0->i=1->20*k-54<=cash) ->
  (4<=k->r=0->w=0->g=0->i=1->20*k-64<=cash) ->
  0<=a.value k r e w g i v ((2:ℤ)^l*D)+p*cash
end Kc
lemma isR{c:oY}{s:TerminalPointNumbers}{j l:ℕ}(q:Kc)(p:ℤ)(rate:q.eoS p j l)(hl:1<=l){db C dt b u n D:ℤ}
  (x:aaH c s)(mv:ukf db C dt c s)
  {cash:ℤ}(pos:0<=cash)
  (y:8*(s.determinantRoot-2*db-C)-4*(s.secondNumerator-s.firstDirection+db)-34-31*c.qW<=cash)
  (OT:db=0->C=0->uct.a6e c s cash/\wc c s cash)
  (d:db=0->0<C ->
    40*(s.determinantRoot-C)-20*(s.secondNumerator-s.firstDirection)+
      5*s.leading+5*s.finalSource-4*C-28-7*c.qW<=cash)
  (fj:l+3<=j)(I:Frame j l c.qW b c.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (O:s.secondNumerator=0->(c.qW=1\/c.RO=1)->s.finalSource=0)
  (J:s.secondNumerator=0->2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1->s.determinantRoot<=1)
  (N:0<s.secondNumerator->s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0/\n-n%2<=D/\min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.ayf<=(2:ℤ)^l*n):
  q.GO db C<=q.value s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource (s.secondNumerator-s.firstDirection) s.secondNumerator c.qW
  c.RO ((2:ℤ)^l*D)+p*(cash+2*C):=by
 have ord:=I.ord
 obtain⟨hd,hp0,hp,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,f⟩|⟨rfl,rfl,B,m,f⟩
 ·simpa only[Kc.GO,mul_zero,add_zero] using cost I O J cash pos (by simpa using y) (wg x (OT rfl rfl).1 (OT rfl rfl).2) (wh x (OT rfl rfl).1) (wm x (OT rfl rfl).1)
 ·obtain⟨k,r,w,e⟩:=f.paid x
  have h2:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ oQ
  obtain⟨z,hz⟩:=h2.trans I.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have wa:=I.lo
  have hD:0<=D:=by omega
  have Q:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) hD)
  unfold Kc.GO Kc.value
  rw[f.low,f.three]
  have no:=f.noG
  rw[if_neg (by omega: ¬ 0<s.secondNumerator)]
  have R:0<=cash+2*s.leading:=by have:=x.leading_nonneg;omega
  linear_combination mul_nonneg hp0 R+Q-q.k*k-q.r*r-q.w*w-q.e*e-q.g*no
 have ss:=f.normalize x
 have T:0<s.secondNumerator->s.secondDenominator=0:=by
  intro h
  exact x.coprime_second.resolve_left oQ
 have so:=f.so x 0 (by cases c<;>decide) (by simp)
 have V:0<=c.qW:=by cases c<;>decide
 have i:=bWx (j:=j) (l:=l) oQ oQ (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,V⟩
   (by clear*-so f;have:=f.three;omega) I.gd I.zd
   x.second_numerator_nonneg x.second_denominator_nonneg T x.first_denominator_nonneg
   (by clear*-ord;omega) I.lo
 obtain⟨fr,ns,sh⟩:=i (by
   intro F W lf
   have U:=N F W (by clear*-lf;omega)
   unfold TerminalPointNumbers.ayf at U
   clear*-U
   omega)
 have S:0<=dt-dt%2:=by have:=f.pos;omega
 have v:=f.pos
 have G (hk:2<=s.determinantRoot-2*dt)
    (_hr:2*s.terminalDenominator+s.finalSource-3*dt+dt%2=0)
    (hw:s.secondNumerator-s.firstDirection-dt+dt%2=0)
    (_hg:s.secondNumerator=0)(hi:c.qW=0)(_hv:(0:ℤ)=0):
    max 7 (20*(s.determinantRoot-2*dt)-43)<=cash+2*(2*dt)+4*(dt-dt%2):=by
  have P:=d rfl (by clear*-v;omega)
  have t:=f.a
  have o:=x.second_source_simple
  apply max_le<;>clear*-P t o hk hw hi v<;>omega
 have M (hk:6<=s.determinantRoot-2*dt)
    (_hr:2*s.terminalDenominator+s.finalSource-3*dt+dt%2=0)
    (hw:s.secondNumerator-s.firstDirection-dt+dt%2=1)
    (_hg:s.secondNumerator=0)(hi:c.qW=1):
    20*(s.determinantRoot-2*dt)-54<=cash+2*(2*dt)+4*(dt-dt%2):=by
  have P:=d rfl (by clear*-v;omega)
  have t:=f.a
  have o:=x.second_source_simple
  clear*-P t o hk hw hi v
  omega
 have A (hk:4<=s.determinantRoot-2*dt)
    (_hr:2*s.terminalDenominator+s.finalSource-3*dt+dt%2=0)
    (hw:s.secondNumerator-s.firstDirection-dt+dt%2=0)
    (_hg:s.secondNumerator=0)(hi:c.qW=1):
    20*(s.determinantRoot-2*dt)-64<=cash+2*(2*dt)+4*(dt-dt%2):=by
  have P:=d rfl (by clear*-v;omega)
  have t:=f.a
  have o:=x.second_source_simple
  clear*-P t o hk hw hi v
  omega
 have h:=cost fr ns sh (cash+2*(2*dt)+4*(dt-dt%2))
   oQ (by clear*-y v;omega) G M A
 have H:=mul_nonneg (sub_nonneg.mpr hp) S
 rw[f.three]
 unfold Kc.value at h ⊢
 unfold Kc.GO
 linear_combination h+H
set_option maxHeartbeats 600000 in
lemma iGG(data:A.OR B r)(a:aeF A r)
    (jS c T₀:K[X])(M:um0 data jS c T₀)
    (j l:ℕ)(rate:Kc)(d:ℤ)(paid:rate.eoS d j l)(I:1<=l)(t:l+3<=j)(J e:K[X])(G:J≠0)(H:e≠0)
    (p:A.tA B=J^(2^j))(o:B.den=e^(2^j))
    (f:EL)(w:rationalDerivative f≠0)(C:rho data=f^((2:ℕ)^l))(x:L):
    let g:=ord x (ext (ji (A.tA B)))
    let y:=ord x (ext (A.Rq B))
    rate.GO (ord x (ext (ji jS))) (ord x (ext (ji c))) <=
    rate.value (ord x (ext A.adO)) (2*ord x (ext (A.aeo B))+y) y
      (g-ord x (ext R)) g (Fb D x) (PA D x)
      ((2:ℤ)^l*ord x (rationalDerivative f/f))+d*((uhB D jS c x:ℤ)+2*ord x (ext (ji c))):=by
 obtain⟨kind,site⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x site
 obtain⟨_,ai,av⟩:=site.aiF
 have z:=aWT data a j l (by clear*-t;omega) (.inl t) J e G H p o f w C x
 have h:=u26 data a x
 rw[ai,av] at z h
 dsimp only
 rw[ai,av]
 have N:=uAB1 data a x
 have k:=data.u7y a.p2 a.q2 a.r2 jS c x site pr
 have q:=isR (j:=j) (l:=l) (b:=TN D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate d paid I pr (M x m kind site pr) (Int.natCast_nonneg _) k
  (by
   intro s v
   rw[LD] at s v
   constructor
   ·exact uct.cxB data a.bn a.qn a.p2 a.q2 a.r2 jS c site pr
     (by exact_mod_cast s) (by exact_mod_cast v)
   ·exact we data a jS c site pr (by exact_mod_cast s) (by exact_mod_cast v))
  (wd data a jS c x site pr) t
  z h N (wb data x w C pr)
 dsimp only[CQ.OR.Em] at q
 exact q
set_option maxHeartbeats 600000 in
lemma urc(data:A.OR B r)(a:aeF A r)
   (jS d T₀:K[X])(H:um0 data jS d T₀)
   (j l:ℕ)(rate:Kc)(c:ℤ)(paid:rate.afT c j l)(G:1<=l)(s:l+3<=j)(J e:K[X])(z:J≠0)(C:e≠0)
   (p:A.tA B=J^(2^j))(o:B.den=e^(2^j))
   (f:EL)(t:rationalDerivative f≠0)(w:rho data=f^((2:ℕ)^l))(x:L):
   let g:=ord x (ext (ji (A.tA B)))
   let y:=ord x (ext (A.Rq B))
   rate.GO (ord x (ext (ji jS))) (ord x (ext (ji d))) <=
   rate.value (ord x (ext A.adO)) (2*ord x (ext (A.aeo B))+y) y
    (g-ord x (ext R)) g (Fb D x) (PA D x)
    ((2:ℤ)^l*ord x (rationalDerivative f/f))+c*(uhB D jS d x:ℤ):=by
 obtain⟨kind,site⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x site
 obtain⟨_,ai,av⟩:=site.aiF
 have v:=aWT data a j l (by clear*-s;omega) (.inl s) J e z C p o f t w x
 have h:=u26 data a x
 rw[ai,av] at v h
 dsimp only
 rw[ai,av]
 have I:=uAB1 data a x
 have k:=data.u7y a.p2 a.q2 a.r2 jS d x site pr
 have q:=mna (j:=j) (l:=l) (b:=TN D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate c paid G pr (H x m kind site pr) (Int.natCast_nonneg _) k s
  v h I (wb data x t w pr)
 dsimp only[CQ.OR.Em] at q
 exact q
set_option maxHeartbeats 300000 in
lemma lMb(data:A.OR B r)(a:aeF A r)
    (jS h T₀:K[X])(M:um0 data jS h T₀)
    (j l:ℕ)(rate:sS)(d:ℤ)(paid:rate.afT d ((2:ℤ)^l))(I:2<=l)(H:l+2=j)(J e:K[X])(C:J≠0)(G:e≠0)
    (q:A.tA B=J^(2^j))(p:B.den=e^(2^j))
    (f:EL)(t:rationalDerivative f≠0)(z:rho data=f^((2:ℕ)^l))(x:L){c v:ℤ}
    (bonus:brY ((2:ℤ)^l) (ord x (ext (ji (A.tA B))))
     (ord x (ext (ji B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) c v):
    let g:=ord x (ext (ji (A.tA B)))
    let y:=ord x (ext (A.Rq B))
    rate.GO (ord x (ext (ji jS))) (ord x (ext (ji h))) <=
    rate.value (Fb D x) (PA D x)
      (ord x (ext A.adO)) (2*ord x (ext (A.aeo B))+y) y
      g c v
      ((2:ℤ)^l*ord x (rationalDerivative f/f))+d*(uhB D jS h x:ℤ):=by
 obtain⟨kind,site⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x site
 obtain⟨_,ai,av⟩:=site.aiF
 have w:=bhJ true data a j l oQ oQ (fun _=>by omega) J e C G q p f t z x
 have k:=u26 data a x
 rw[ai,av] at w k
 dsimp only
 rw[ai,av]
 have N:=uAB1 data a x
 have o:=data.u7y a.p2 a.q2 a.r2 jS h x site pr
 have s:=lMg (j:=j) (l:=l) (b:=TN D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate d paid I pr (M x m kind site pr) (Int.natCast_nonneg _) o H
  w bonus k N (wb data x t z pr)
 dsimp only[CQ.OR.Em] at s
 exact s
set_option maxHeartbeats 2200000 in
lemma fPt{b:oY}{s:TerminalPointNumbers}{cash:ℤ}
 (d:aaH b s)(l:uct.a6e b s cash)
 (zg:s.secondNumerator=0)
 (u:0<=2*s.terminalDenominator+s.finalSource)
 (n:s.secondNumerator-s.firstDirection<=2*s.terminalDenominator+s.finalSource+b.qW):
 20*s.determinantRoot+10*(s.secondNumerator-s.firstDirection)-30*(2*s.terminalDenominator+s.finalSource)-60-46*b.qW<=cash:=by
 have g:0<=b.isNode/\b.isNode<=1/\0<=b.qW/\b.qW<=1 /\
    3*b.isNode+b.RO-2*b.qW<=4:=by cases b<;>decide
 have j:0<=s.leading/\-b.qW<=s.middle /\
   s.leading+s.middle<=2*(2*s.terminalDenominator+s.finalSource)+1/\0<=s.finalSource/\s.finalSource<=1:=by
  have f:=d.first_factor
  have h:=d.first_source_simple
  have a:=d.leading_nonneg
  have m:=d.middle_lower
  have e:=d.second_source_simple
  have p:=d.second_factor
  have o:=d.D_eq
  have w:=d.cross_polynomial_nonneg
  clear*-f h a m e p o w
  omega
 let O:=2*(2*s.terminalDenominator+s.finalSource)+4-2*(s.secondNumerator-s.firstDirection)+2*b.qW
 have q:uct.aW4 s b.isNode O:=by
  unfold uct.aW4
  dsimp only[O]
  have t:=d.wronskian
  have v:=d.uiX
  have r:=d.first_numerator_nonneg
  clear*-g j n u zg t v r
  refine⟨?_,.inr ?_,?_,?_,?_⟩<;>omega
 have c:3*b.isNode+b.RO-2*b.qW<=max 1 O:=by dsimp only[O];clear*-g n;omega
 have k:=(l O q c).1
 dsimp only[O] at k
 clear*-k g j
 split_ifs at k<;>omega
set_option maxHeartbeats 2000000 in
lemma ir1{d:oY}{s:TerminalPointNumbers}{j l:ℕ}(q:sS)(p:ℤ)(rate:q.aZE p ((2:ℤ)^l))(hl:2<=l){db J dt b u n D:ℤ}
  (I:aaH d s)(mv:ukf db J dt d s)
  {o:ℤ}(pos:0<=o)
  (C:8*(s.determinantRoot-2*db-J)-4*(s.secondNumerator-s.firstDirection+db)-34-31*d.qW<=o)
  (OT:db=0->J=0->uct.a6e d s o)
  (t:db=0->0<J ->
    40*(s.determinantRoot-J)-20*(s.secondNumerator-s.firstDirection)+
      5*s.leading+5*s.finalSource-4*J-28-7*d.qW<=o)
  (fj:l+2=j)(M:Frame j l d.qW b d.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  {c x:ℤ}(bonus:brY ((2:ℤ)^l) s.secondNumerator s.secondDenominator u n D c x)
  (S:s.secondNumerator=0->(d.qW=1\/d.RO=1)->s.finalSource=0)
  (O:s.secondNumerator=0->2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1->s.determinantRoot<=1)
  (R:0<s.secondNumerator->s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0/\n-n%2<=D/\min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.ayf<=(2:ℤ)^l*n):
  q.GO db J<=q.value d.qW d.RO s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource s.secondNumerator c x ((2:ℤ)^l*D)+p*o:=by
 have y:0<s.secondNumerator->d.qW<=s.finalSource:=by
  intro N
  have low:d.qW=0\/(d.isNode=1/\d.qW=1):=by cases d<;>decide
  rcases low with h|⟨W,hi⟩
  ·have:=I.second_source_simple;omega
  rw[I.originY1 W,if_pos N,hi]
 have ord:=M.ord
 obtain⟨hp,hpn,hd,hx,hc,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,f⟩|⟨rfl,rfl,B,m,f⟩
 ·simpa only[sS.GO,mul_zero,add_zero] using cost (b91 fj hl M S O bonus) y o pos (by simpa using C)
    (fun V=>fPt I (OT rfl rfl) V M.st.rn (by
     rcases M.cases with H|H
     ·exact H.2.1
     ·have N:=H.1;clear*-N V;omega))
 ·obtain⟨k,r,w,e⟩:=f.paid I
  have h2:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ oQ
  obtain⟨z,hz⟩:=h2.trans M.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have wa:=M.lo
  have hD:0<=D:=by omega
  have T:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) hD)
  unfold sS.GO sS.value
  rw[f.low,f.three]
  have no:=f.noG
  rw[if_neg (by omega: ¬ 0<s.secondNumerator)]
  have OT:=mul_nonneg hc bonus.cn
  have v:=mul_nonneg hx (M.zn.trans bonus.cov)
  linear_combination mul_nonneg hpn pos+T+OT+v-q.k*k-q.r*r-q.e*e-q.g*no
 have ss:=f.normalize I
 have i:0<s.secondNumerator->s.secondDenominator=0:=by
  intro h
  exact I.coprime_second.resolve_left oQ
 have so:=f.so I 0 (by cases d<;>decide) (by simp)
 have F:0<=d.qW:=by cases d<;>decide
 have fs:=bWx (j:=j) (l:=l) oQ oQ (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,F⟩
   (by clear*-so f;have:=f.three;omega) M.gd M.zd
   I.second_numerator_nonneg I.second_denominator_nonneg i I.first_denominator_nonneg
   (by clear*-ord;omega) M.lo
 obtain⟨fr,ns,sh⟩:=fs (by
   intro N cg lf
   have W:=R N cg (by clear*-lf;omega)
   unfold TerminalPointNumbers.ayf at W
   clear*-W
   omega)
 have P:0<=dt-dt%2:=by have:=f.pos;omega
 have h:=cost (b91 fj hl fr ns sh bonus) y (o+8*(dt-dt%2)) oQ
    (by clear*-P C;omega) (by
     intro V
     have wi:=fr.cases
     have rn:=fr.st.rn
     have J:=f.pos
     have pc:=t rfl (by clear*-J;omega)
     have Q:=f.a
     have se:=I.second_source_simple
     rcases wi with G|A
     ·have U:=G.2.1
      clear*-U F J pos pc Q se rn
      omega
     ·have N:=A.1;clear*-N V;omega)
 have v:=mul_nonneg (sub_nonneg.mpr hp) P
 rw[f.three]
 unfold sS.value at h ⊢
 unfold sS.GO
 linear_combination h+v
set_option maxHeartbeats 750000 in
lemma iFI(data:A.OR B r)(a:aeF A r)
    (jS d T₀:K[X])(O:um0 data jS d T₀)
    (j l:ℕ)(rate:sS)(h:ℤ)(paid:rate.aZE h ((2:ℤ)^l))(N:2<=l)(M:l+2=j)(J e:K[X])(H:J≠0)(I:e≠0)
    (q:A.tA B=J^(2^j))(p:B.den=e^(2^j))
    (f:EL)(t:rationalDerivative f≠0)(C:rho data=f^((2:ℕ)^l))(x:L){c v:ℤ}
    (bonus:brY ((2:ℤ)^l) (ord x (ext (ji (A.tA B))))
     (ord x (ext (ji B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) c v):
    let g:=ord x (ext (ji (A.tA B)))
    let y:=ord x (ext (A.Rq B))
    rate.GO (ord x (ext (ji jS))) (ord x (ext (ji d))) <=
    rate.value (Fb D x) (PA D x)
      (ord x (ext A.adO)) (2*ord x (ext (A.aeo B))+y) y
      g c v
      ((2:ℤ)^l*ord x (rationalDerivative f/f))+h*(uhB D jS d x:ℤ):=by
 obtain⟨kind,site⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x site
 obtain⟨_,ai,av⟩:=site.aiF
 have w:=bhJ true data a j l oQ oQ (fun _=>by omega) J e H I q p f t C x
 have k:=u26 data a x
 rw[ai,av] at w k
 dsimp only
 rw[ai,av]
 have P:=uAB1 data a x
 have o:=data.u7y a.p2 a.q2 a.r2 jS d x site pr
 have s:=ir1 (j:=j) (l:=l) (b:=TN D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate h paid N pr (O x m kind site pr) (Int.natCast_nonneg _) o
  (by
   intro z G
   rw[LD] at z G
   exact uct.cxB data a.bn a.qn a.p2 a.q2 a.r2 jS d site pr
     (by exact_mod_cast z) (by exact_mod_cast G))
  (wd data a jS d x site pr) M
  w bonus k P (wb data x t C pr)
 dsimp only[CQ.OR.Em] at s
 exact s
set_option maxHeartbeats 2000000 in
lemma ihC{d:oY}{s:TerminalPointNumbers}{j l:ℕ}(q:sS)(p:ℤ)(rate:q.aWR p ((2:ℤ)^l))(F:2<=l){db H dt b u n D:ℤ}
  (J:aaH d s)(mv:ukf db H dt d s)
  {o:ℤ}(pos:0<=o)
  (A:8*(s.determinantRoot-2*db-H)-4*(s.secondNumerator-s.firstDirection+db)-34-31*d.qW<=o)
  (OT:db=0->H=0->uct.a6e d s o)
  (t:db=0->0<H ->
    40*(s.determinantRoot-H)-20*(s.secondNumerator-s.firstDirection)+
      5*s.leading+5*s.finalSource-4*H-28-7*d.qW<=o)
  (i:l+2=j)(I:Frame j l d.qW b d.RO s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  {c x:ℤ}(bonus:brY ((2:ℤ)^l) s.secondNumerator s.secondDenominator u n D c x)
  (R:s.secondNumerator=0->(d.qW=1\/d.RO=1)->s.finalSource=0)
  (M:s.secondNumerator=0->2*s.terminalDenominator+s.finalSource=1 ->
    s.secondNumerator-s.firstDirection=1->s.determinantRoot<=1)
  (Q:0<s.secondNumerator->s.crossPolynomial<s.secondNumerator ->
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) ->
    u=0/\n-n%2<=D/\min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.ayf<=(2:ℤ)^l*n):
  q.GO db H<=q.value d.qW d.RO s.determinantRoot (2*s.terminalDenominator+s.finalSource)
  s.finalSource s.secondNumerator c x ((2:ℤ)^l*D)+p*o+q.k*(s.secondNumerator-s.firstDirection+db):=by
 have ord:=I.ord
 obtain⟨hp,hpn,hd,hx,hc,cost⟩:=rate
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,f⟩|⟨rfl,rfl,B,m,f⟩
 ·simpa only[sS.GO,mul_zero,add_zero] using cost (b91 i F I R M bonus) o pos (by simpa using A)
    (fun U=>fPt J (OT rfl rfl) U I.st.rn (by
     rcases I.cases with G|G
     ·exact G.2.1
     ·have O:=G.1;clear*-O U;omega))
 ·obtain⟨k,r,w,e⟩:=f.paid J
  have h2:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,<-pow_succ];exact pow_dvd_pow _ oQ
  obtain⟨z,hz⟩:=h2.trans I.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have wa:=I.lo
  have hD:0<=D:=by omega
  have S:=mul_nonneg hd (mul_nonneg (show (0:ℤ)<=2^l by positivity) hD)
  unfold sS.GO sS.value
  rw[f.low,f.three]
  have no:=f.noG
  rw[if_neg (by omega: ¬ 0<s.secondNumerator)]
  have OT:=mul_nonneg hc bonus.cn
  have v:=mul_nonneg hx (I.zn.trans bonus.cov)
  linear_combination mul_nonneg hpn pos+S+OT+v-q.k*k-q.r*r-q.e*e-q.g*no-q.k*w
 have ss:=f.normalize J
 have V:0<s.secondNumerator->s.secondDenominator=0:=by
  intro h
  exact J.coprime_second.resolve_left oQ
 have so:=f.so J 0 (by cases d<;>decide) (by simp)
 have W:0<=d.qW:=by cases d<;>decide
 have fs:=bWx (j:=j) (l:=l) oQ oQ (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,W⟩
   (by clear*-so f;have:=f.three;omega) I.gd I.zd
   J.second_numerator_nonneg J.second_denominator_nonneg V J.first_denominator_nonneg
   (by clear*-ord;omega) I.lo
 obtain⟨fr,ns,sh⟩:=fs (by
   intro O cg lf
   have hn:=Q O cg (by clear*-lf;omega)
   unfold TerminalPointNumbers.ayf at hn
   clear*-hn
   omega)
 have N:0<=dt-dt%2:=by have:=f.pos;omega
 have h:=cost (b91 i F fr ns sh bonus) (o+8*(dt-dt%2)) oQ
    (by clear*-N A;omega) (by
     intro U
     have wi:=fr.cases
     have rn:=fr.st.rn
     have H:=f.pos
     have pc:=t rfl (by clear*-H;omega)
     have P:=f.a
     have se:=J.second_source_simple
     rcases wi with C|y
     ·have T:=C.2.1
      clear*-T W H pos pc P se rn
      omega
     ·have O:=y.1;clear*-O U;omega)
 have v:=mul_nonneg (sub_nonneg.mpr hp) N
 rw[f.three]
 unfold sS.value at h ⊢
 unfold sS.GO
 linear_combination h+v
set_option maxHeartbeats 750000 in
lemma en2(data:A.OR B r)(a:aeF A r)
    (jS d T₀:K[X])(P:um0 data jS d T₀)
    (j l:ℕ)(rate:sS)(h:ℤ)(paid:rate.aWR h ((2:ℤ)^l))(O:2<=l)(N:l+2=j)(J e:K[X])(I:J≠0)(M:e≠0)
    (s:A.tA B=J^(2^j))(q:B.den=e^(2^j))
    (f:EL)(v:rationalDerivative f≠0)(G:rho data=f^((2:ℕ)^l))(x:L){c w:ℤ}
    (bonus:brY ((2:ℤ)^l) (ord x (ext (ji (A.tA B))))
     (ord x (ext (ji B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) c w):
    let g:=ord x (ext (ji (A.tA B)))
    let y:=ord x (ext (A.Rq B))
    rate.GO (ord x (ext (ji jS))) (ord x (ext (ji d))) <=
    rate.value (Fb D x) (PA D x)
      (ord x (ext A.adO)) (2*ord x (ext (A.aeo B))+y) y
      g c w
      ((2:ℤ)^l*ord x (rationalDerivative f/f))+h*(uhB D jS d x:ℤ)+rate.k*(g-ord x (ext R)+ord x (ext (ji jS))):=by
 obtain⟨kind,site⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x site
 obtain⟨_,ai,av⟩:=site.aiF
 have z:=bhJ true data a j l oQ oQ (fun _=>by omega) J e I M s q f v G x
 have o:=u26 data a x
 rw[ai,av] at z o
 dsimp only
 rw[ai,av]
 have Q:=uAB1 data a x
 have p:=data.u7y a.p2 a.q2 a.r2 jS d x site pr
 have t:=ihC (j:=j) (l:=l) (b:=TN D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate h paid O pr (P x m kind site pr) (Int.natCast_nonneg _) p
  (by
   intro C H
   rw[LD] at C H
   exact uct.cxB data a.bn a.qn a.p2 a.q2 a.r2 jS d site pr
     (by exact_mod_cast C) (by exact_mod_cast H))
  (wd data a jS d x site pr) N
  z bonus o Q (wb data x v G pr)
 dsimp only[CQ.OR.Em] at t
 exact t
set_option maxHeartbeats 600000 in
lemma lMa(data:A.OR B r)(a:aeF A r)
    (jS h T₀:K[X])(H:um0 data jS h T₀)
    (j l:ℕ)(rate:sS)(paid:rate.Tt ((2:ℤ)^l))(G:2<=l)(C:l+2=j)(J e:K[X])(w:J≠0)(z:e≠0)
    (o:A.tA B=J^(2^j))(k:B.den=e^(2^j))
    (f:EL)(q:rationalDerivative f≠0)(v:rho data=f^((2:ℕ)^l))(x:L){c s:ℤ}
    (bonus:brY ((2:ℤ)^l) (ord x (ext (ji (A.tA B))))
     (ord x (ext (ji B.den))) (ord x f) (ord x (f+1)) (ord x (rationalDerivative f/f)) c s):
    let g:=ord x (ext (ji (A.tA B)))
    let y:=ord x (ext (A.Rq B))
    rate.GO (ord x (ext (ji jS))) (ord x (ext (ji h))) <=
    rate.value (Fb D x) (PA D x)
      (ord x (ext A.adO)) (2*ord x (ext (A.aeo B))+y) y
      g c s
      ((2:ℤ)^l*ord x (rationalDerivative f/f)):=by
 obtain⟨kind,site⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x site
 obtain⟨_,ai,av⟩:=site.aiF
 have t:=bhJ true data a j l oQ oQ (fun _=>by omega) J e w z o k f q v x
 have d:=u26 data a x
 rw[ai,av] at t d
 dsimp only
 rw[ai,av]
 have I:=uAB1 data a x
 have p:=lMf (j:=j) (l:=l) (b:=TN D x) (u:=ord x f)
  (n:=ord x (f+1)) (D:=ord x (rationalDerivative f/f)) rate paid G pr (H x m kind site pr) C
  t bonus d I (wb data x q v pr)
 dsimp only[CQ.OR.Em] at p
 exact p
