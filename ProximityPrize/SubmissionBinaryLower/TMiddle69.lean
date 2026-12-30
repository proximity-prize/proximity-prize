import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
section ProofsTMiddle69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
structure Middle69 (i v k r e w g a:ℤ) : Prop where
  shift : a+2*g-2*w<=k \/ r-2*w<=2*k
  three : g=0 -> v=1 -> k=1-2*w \/ 2+r-2*w<=2*k
  small : g=0 -> r=1 -> w=1 -> False
  large : w<=r+i \/ 2*w+e<=r+2*g+2*i \/ 10*w+4*e<=8*r+8*g+10*i+4
private lemma uCXR {i r w g e q t m f c j b:ℤ}(h1:t=2*j+e)(h2:q=t+2*f)(h3:r=t+2*c)(h4:-i<=b)(h5:2*w-r<=max 0 (2*m-q)+2*i)(h6:f-i-(g-w)-(max 0 (q-(m+1)/2-b-i)+1)/2<=j+2*c)(d:r<=q)(a:r+2*i<2*w) :
    2*w+e<=r+2*g+2*i \/ 10*w+4*e<=8*r+8*g+10*i+4:=by
  have h:2*w-r<=2*m-q+2*i:=by omega
  clear h5
  by_cases k:q<=(m+1)/2+b+i
  .left;omega
  right;omega
private lemma uCXS {b:ℤ} {d:TerminalSiteKind} {n:TerminalPointNumbers}(p:TerminalPointRows d n)(e:ugh.Site d.lowAllowance b d.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))(o:2*n.terminalDenominator+n.finalSource+d.lowAllowance<n.secondNumerator-n.firstDirection ->
       n.secondNumerator-n.firstDirection=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource)) :
    Middle69 d.lowAllowance d.threeCredit n.determinantRoot (2*n.terminalDenominator+n.finalSource)
      n.finalSource (n.secondNumerator-n.firstDirection) n.secondNumerator n.leading:=by
  let r:=2*n.terminalDenominator+n.finalSource;let w:=n.secondNumerator-n.firstDirection
  have y:r=n.firstCoefficient+2*n.crossPolynomial:=by
    have h:=p.second_factor;have z:=p.D_eq;unfold r;omega
  have aa:2*n.shiftedRoot=r+n.wronskianOrder-2*w:=by
    have u:=p.w_eq;have v:=p.phi_eq;have q:=p.wronskian;unfold w;omega
  have pm:n.polarOrder=n.leading+2*n.secondNumerator-2*w:=by
    have a:=p.polar_eq;unfold w;omega
  have nq:0<=n.wronskianOrder:=by
    have u:=p.effective_pole_nonneg;have v:=p.effective_pole_cap;omega
  have shift:2*w-r<=max 0 (2*n.effectivePole-n.wronskianOrder)+2*d.lowAllowance:=by
    have h:=p.shift_cap;have l:=p.loss;have v:=p.phi_eq;unfold w;omega
  have i:=p.middle_plane;unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at i;rw [p.umD] at i
  have fee : n.firstNumerator-d.lowAllowance-(n.secondNumerator-w)-
      (max 0 (n.wronskianOrder-(n.effectivePole+1)/2-n.middle-d.lowAllowance)+1)/2<=n.secondCoefficient+2*n.crossPolynomial:=by
    have eq:n.secondNumerator-w=n.firstDirection:=by unfold w;omega
    rwa [eq]
  have f:=uCXR p.second_factor p.wronskian y p.middle_lower shift fee;have ab:=p.root_triangle;change Middle69 _ _ _ r _ w _ _;constructor
  .omega
  .intro g v
   have j:d=.three:=by clear*-v;cases d <;> simp_all [TerminalSiteKind.threeCredit]
   have tp:=p.polar_triangle;have a:=p.three_leading j;have cap:=p.three_effective_pole_cap j;have m:=p.effective_pole_nonneg;omega
  .intro g er ew
   have en:n.finalSource=1:=by
    have v:=p.second_source_simple;unfold r at er;omega
   have s:d.isNode=0:=by
    by_contra hn
    have t:d.isNode=1:=by clear*-hn;cases d <;> simp_all [TerminalSiteKind.isNode]
    have he:=p.originY1 t;rw[if_neg (by omega)] at he
    omega
   have iz:d.lowAllowance=0:=by
    clear*-s;cases d <;> simp_all [TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance]
   have x:r<=n.wronskianOrder:=by
    have u:=p.uiX;have a:=p.first_numerator_nonneg;have b:=p.second_factor;have q:=p.wronskian;omega
   have c:=f x (by omega)
   omega
  .by_cases z:w<=r+d.lowAllowance
   .exact Or.inl z
   right
   have u:=o (by exact lt_of_not_ge z)
   change w=2*n.secondNumerator+n.leading-r at u;have ki:=e.k;have ii:=e.ii;have rn:=e.rn;change 0<=r at rn;have h:=p.shift_triangle;exact f (by omega) (by omega)
lemma uqy {f:Bool}(data:A.TerminalData B r)(b:NativeInputs A r)(x:L)
    {j l:ℕ} {z u a d:ℤ}(c:EFrame f j l (ucY D x) (uem D x) (udQ D x)
      (ord x (ext A.terminalK)) (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
      (ord x (ext (A.terminalY B))) (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))) z u a d) :
    Middle69 (ucY D x) (udQ D x) (ord x (ext A.terminalK))
      (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))) (ord x (ext (A.terminalY B)))
      (ord x (ext (planeMap (A.secondG B)))-ord x (ext R))
      (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (D.gj 2)))):=by
  obtain ⟨kind,h⟩:=ujT D b.cap x
  obtain ⟨m,p⟩:=data.point_rows b.p0 b.bn b.qn b.p2 b.q2 b.r2
    b.Tn b.norm b.width b.cap b.primitive x h
  obtain ⟨_,ai,av⟩:=h.site_values;rw[ai,av] at c ⊢;apply uCXS p c.st;have i:=c.st.k;have e:=c.cases;dsimp only at e
  change 2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))+kind.lowAllowance <
    ord x (ext (planeMap (A.secondG B)))-ord x (ext R) -> _
  intro g
  change ord x (ext (planeMap (A.secondG B)))-ord x (ext R) =
    2*ord x (ext (planeMap (A.secondG B)))+ord x (ext (planeMap (D.gj 2)))-
     (2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
  rcases e with ⟨_,u,_⟩|⟨_,_,_,⟨_,_,_,u,_⟩|⟨u,_⟩|⟨u,_⟩⟩
  .omega
  .exact u.resolve_left (not_le.mpr g)
  .omega
  .exact u
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTMiddle69
section ProofsTZ5Locator67
section EarlierProof
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60.Z5
open Polynomial ubQ
open scoped BigOperators Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "∂" => rationalDerivative
structure Split (Y₀:E) : Prop where
 nz:Y₀ ≠ 0
 dy : ∂ Y₀ ≠ 0
 simple : ∀ l:ℕ,l < 4 -> ∃ V:E,∂ V = 0 /\ ∂ Y₀ = V^(2^l)
 split : ∀ l:ℕ,l < 4 -> ∃ P V:E,P ≠ 0 /\ (∀ x,0 <= ord x P) /\
   spatialDegree P < 2*(2:ℤ)^l /\ Y₀/∂ Y₀ = P + (V^2)^(2^l)
lemma nz {A:E}(d : ∂ A ≠ 0) : A ≠ 0:=by
 intro h;apply d;rw[h,umm]
lemma uzS (A:E) : ∂ (A^2) = 0:=by rw[pow_two,ugO,mul_comm A,CharTwo.add_self_eq_zero]
lemma add_zero (A:E) : A + A = 0:=CharTwo.add_self_eq_zero _
lemma cancel_pow (a b:E)(d:ℕ) :
 (a+b)^(2^d) = a^(2^d)+b^(2^d) :=
 add_pow_char_pow _ _ 2 d
lemma ds_shift {A V:E}(a:∂ V=0) : ∂ (A+V)=∂ A:=by rw[ufR,a,_root_.add_zero]
lemma uDIR {l:ℕ}(d:l<4) {p n a b:ℤ}(c:p=(2:ℤ)^l)(e:n-n%2 <= p*a)(f:a-a%2 <= b) : max (n-n%16) (n+2-(n+2)%16-4) <= p*b:=by
 rw[max_le_iff];subst p
 interval_cases l <;> norm_num at * <;> omega
lemma uAk3 {A:E}(a:A≠0)(b:∂ A≠0)(x:F) :
 ord x (A/∂ A)<=ord x A%2:=by
 rw[ord_div x a b];have:=ugV x a b;omega
lemma uAk0 {A:E}(b:A≠0)(a:∂ A≠0) :
 1 <= spatialDegree (A/∂ A):=by
 rw[ufz b a];have:=ujh A a;omega
variable {Y₀ M U:FractionRing (Polynomial F)} {l:Nat}
lemma shifted (s:Split Y₀)(A:E)(c:l<4)(b:A+Y₀/∂ Y₀=U^(2^l))(a:∂ U≠0) :
 ∃ P W:E,P≠0 /\ (∀x,0<=ord x P) /\ spatialDegree P<2*(2:ℤ)^l /\
  W≠0 /\ ∂ W=∂ U /\ A+P=W^(2^l):=by
 obtain ⟨P,V,pn,reg,hd,de⟩:=s.split l c;have ds:∂ (U+V^2)=∂ U:=by rw[ufR,uzS,_root_.add_zero]
 refine ⟨P,U+V^2,pn,reg,hd,nz (by rw[ds];exact a),ds,?_⟩
 rw[cancel_pow,<-b,de,<-add_assoc,add_assoc (A+P),add_zero,_root_.add_zero]
lemma uBDf (s:Split Y₀)(f:M≠0)(d:∂ M≠0)(g:l<4)(i:M/∂ M+Y₀/∂ Y₀=U^(2^l))(a:∂ U≠0) :
 spatialDegree ((∂ U)^(2^l)/(M/∂ M)^2) <= 0:=by
 obtain ⟨P,W,pn,_,hd,wn,dw,e⟩:=shifted s _ g i a;have c:=div_ne_zero f d;have k:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have deg:=ukm k;rw[e,udA wn,Nat.cast_pow,Nat.cast_ofNat] at deg;have h:∂ W≠0:=by rw[dw];exact a
 have b:=ujh W h;rw[dw] at b;have j:=uAk0 f d
 rw[ufz (pow_ne_zero _ a) (pow_ne_zero _ c),udA a,
   udA c,Nat.cast_pow,Nat.cast_ofNat]
 clear*-g hd deg b j
 interval_cases l <;> norm_num at * <;> omega
lemma uAkz (s:Split Y₀)(f:M≠0)(d:∂ M≠0)(g:l<4)(j:M/∂ M+Y₀/∂ Y₀=U^(2^l))(a:∂ U≠0)(x:F) :
 -2*(ord x M%2) <= ord x ((∂ U)^(2^l)/(M/∂ M)^2):=by
 obtain ⟨P,W,pn,reg,_,wn,dw,e⟩:=shifted s _ g j a;have c:=div_ne_zero f d;have m:M/∂ M+P≠0:=by rw[e];exact pow_ne_zero _ wn
 have h:=ulG x c pn m;rw[e,ord_pow x wn,Nat.cast_pow,Nat.cast_ofNat] at h;have i:∂ W≠0:=by rw[dw];exact a
 have b:=ugV x wn i;rw[dw] at b;have k:=uAk3 f d x;have r:=reg x
 rw[ord_div x (pow_ne_zero _ a) (pow_ne_zero _ c),ord_pow x a,
   ord_pow x c,Nat.cast_pow,Nat.cast_ofNat]
 clear*-g h b k r
 interval_cases l <;> norm_num at * <;> omega
variable {f:FractionRing (Polynomial F)}
lemma derivative_one : ∂ (1:E) = 0:=by rw[<-one_pow (2:ℕ),uzS]
lemma near_order (d:∂ f≠0)(x:F) :
 ord x (f+1)-ord x (f+1)%2 <= ord x (∂ f):=by
 have c:∂ (f+1)=∂ f:=ds_shift derivative_one;have a:∂ (f+1)≠0:=by rw[c];exact d
 have b:=ugV x (nz a) a;rwa[c] at b
lemma near_unit (s:Split Y₀)(a:∂ f≠0)(x:F)(c:0<=ord x Y₀)(uy:ord x (∂ Y₀)=0)(b:ord x f=0)(e:12<=ord x (f+1)) :
 ord x (∂ (Y₀*f))=0:=by
 have d:=near_order a x
 have h:=uiJ x (mul_ne_zero s.dy (nz a)) (mul_ne_zero s.nz a) (by
   rw[ord_mul x s.dy (nz a),ord_mul x s.nz a];omega)
 rw[ugO,h.2,ord_mul x s.dy (nz a),uy,b,_root_.add_zero]
lemma uAWf (s:Split Y₀)(a:∂ f≠0)(b:∂ (Y₀*f)≠0)(x:F)(uy:ord x (∂ Y₀)=0)(c:ord x f=0)(d:0<ord x Y₀+ord x (∂ f/f)) :
 ord x (∂ (Y₀*f))=0 /\
 ord x (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀)=ord x (∂ f/f)+2*ord x Y₀:=by
 rw[ord_div x a (nz a),c,sub_zero] at d ⊢
 have h:=uiJ x (mul_ne_zero s.dy (nz a)) (mul_ne_zero s.nz a) (by
   rw[ord_mul x s.dy (nz a),ord_mul x s.nz a,uy,c];omega)
 have unit:ord x (∂ (Y₀*f))=0:=by
  rw[ugO,h.2,ord_mul x s.dy (nz a),uy,c,_root_.add_zero]
 refine ⟨unit,?_⟩
 have e:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=Y₀^2*∂ f/(∂ (Y₀*f)*∂ Y₀):=by
  rw[div_add_div _ _ b s.dy];congr 1;rw[ugO];linear_combination (Y₀*f*∂ Y₀)*CharTwo.two_eq_zero (R:=E)
 rw[e,ord_div x (mul_ne_zero (pow_ne_zero 2 s.nz) a) (mul_ne_zero b s.dy),
   ord_mul x (pow_ne_zero 2 s.nz) a,ord_pow x s.nz,ord_mul x b s.dy,unit,uy]
 norm_num;omega
lemma uCa8 (a:∂ f≠0)(x:F)(e:ord x f=0)(c:ord x (f+1)%2=1) :
 ord x (∂ f/f)=ord x (f+1)-1:=by
 have b:∂ (f+1)=∂ f:=ds_shift derivative_one;have d:∂ (f+1)≠0:=by rw[b];exact a
 rw[ord_div x a (nz a),e,sub_zero,<-b];exact (uq2 x (nz d) c).2
lemma near_D (a:∂ f≠0)(x:F)(b:ord x f=0) :
 ord x (f+1)-ord x (f+1)%2<=ord x (∂ f/f):=by
 rw[ord_div x a (nz a),b,sub_zero];exact near_order a x
lemma uDF4 {g e D c b p:ℤ}(i:l<4)(h:p=(2:ℤ)^l)(f:32∣g)(d:p*c=D+2*e)(a:c-c%2<=b) :
 D-8<=p*b-2*e /\ (g-2*e<=p*b-2*e \/ 2*D-g+2*e<=p*b-2*e):=by
 subst p
 interval_cases l <;> norm_num at * <;> omega
def uAoj (e D y:ℤ) : Prop :=
 ∀g:ℤ,32∣g -> D-8<=y /\ (g-2*e<=y \/ 2*D-g+2*e<=y)
lemma ratio_near (s:Split Y₀)(b:∂ f≠0)(c:∂ (Y₀*f)≠0)(i:l<4)(h:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=U^(2^l))(a:∂ U≠0)(x:F)(k:0<=ord x Y₀)(uy:ord x (∂ Y₀)=0)(d:ord x f=0)(n:0<ord x (f+1)) :
 uAoj (ord x Y₀) (ord x (∂ f/f)) (ord x ((∂ U)^(2^l)/(Y₀*f/∂ (Y₀*f))^2)):=by
 have e:=mul_ne_zero s.nz (nz b);intro g gd
 by_cases j:0<ord x Y₀+ord x (∂ f/f)
 .obtain ⟨unit,ord⟩:=uAWf s b c x uy d j
  rw[h,ord_pow x (nz a),Nat.cast_pow,Nat.cast_ofNat] at ord
  rw[ord_div x (pow_ne_zero _ a) (pow_ne_zero _ (div_ne_zero e c)),
     ord_pow x a,ord_pow x (div_ne_zero e c),ord_div x e c,unit,
     ord_mul x s.nz (nz b),d,_root_.add_zero,sub_zero,Nat.cast_pow,Nat.cast_ofNat]
  exact uDF4 i rfl gd ord (ugV x (nz a) a)
 have m:=near_D b x d;have bound:=uAkz s e c i h a x;rw[ord_mul x s.nz (nz b),d,_root_.add_zero] at bound;omega
lemma uA8Q (s:Split Y₀)(a:∂ f≠0)(e:∂ (Y₀*f)≠0)(R:E)(b:Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀=R^(16:ℕ))(x:F)(j:0<=ord x Y₀)(uy:ord x (∂ Y₀)=0)(c:ord x f=0)(l:0<ord x (f+1)) :
 (ord x (∂ f/f)+2*ord x Y₀)%16=0:=by
 by_cases d:0<ord x Y₀+ord x (∂ f/f)
 .have h:=(uAWf s a e x uy c d).2
  have g:R≠0:=by
   intro i;have z:ord x (0:E)=0:=by simp[ord]
   rw[b,i,zero_pow (by decide : (16:ℕ)≠0),z] at h
   omega
  rw[b,ord_pow x g] at h;norm_num at h;omega
 have k:=near_D a x c;omega
lemma uDLl (s:Split Y₀)(j:∂ f≠0)(g:l<4)(m:∂ (Y₀*f)=U^(2^l))(k:∂ U≠0)(x:F)(n:0<=ord x Y₀)(o:12<=ord x (f+1)) :
 max (ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%16) (ord x Y₀+ord x (f+1)+2-(ord x Y₀+ord x (f+1)+2)%16-4) <= (2:ℤ)^l*ord x (∂ U):=by
 obtain ⟨V,dv,hv⟩:=s.simple l g
 have b:∂ (Y₀*(f+1))=(U+V)^(2^l):=by
  rw[cancel_pow,<-hv,<-m,mul_add,mul_one,ufR]
 have d:∂ (U+V)=∂ U:=ds_shift dv;have c:∂ (U+V)≠0:=by rw[d];exact k
 have e:∂ (f+1)≠0:=by rw[ufR,derivative_one,_root_.add_zero];exact j
 have a:=nz c;have i:∂ (Y₀*(f+1))≠0:=by rw[b];exact pow_ne_zero _ a
 have h:=ugV x (mul_ne_zero s.nz (nz e)) i;rw[b,ord_pow x a,Nat.cast_pow,Nat.cast_ofNat,ord_mul x s.nz (nz e)] at h;have q:=ugV x a c;rw[d] at q;exact uDIR g rfl (by omega:ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%2 <= (2:ℤ)^l*ord x (U+V)) q
lemma uDPn (s:Split Y₀)(A R:E)(c:A+Y₀/∂ Y₀=R^(16:ℕ))(b:A≠0)(x:F)(a:ord x A<0) : 16 ∣ ord x A:=by
 obtain ⟨P,V,pn,reg,_,de⟩:=s.split 3 (by decide)
 have h:A+P=(R+V)^(2^4):=by
  rw[cancel_pow,show 2^4=(16:ℕ) by decide,<-c,de,<-add_assoc,
   add_assoc (A+P),<-pow_mul,show 2*2^3=(16:ℕ) by decide,add_zero,_root_.add_zero]
 have z:=uiJ x b pn (a.trans_le (reg x))
 have n:R+V≠0:=by
  intro d;apply z.1
  rw[h,d,zero_pow (by decide : 2^4≠(0:ℕ))]
 rw[<-z.2,h,ord_pow x n];norm_num
def tariff (m:ℤ):ℤ:=if 8<=m%16 then -8 else if 4<=m%16 then -4 else 0
lemma floor_log {a b t p:ℤ}(e:0<l)(j:l<4)(g:p=(2:ℤ)^l)(h:t%4<=1)(i:a-a%2<=b)(f:t-p*a<=t%2)(c:t-p*a<0 -> 16 ∣ t-p*a) :
 tariff t<=p*(b-a):=by
 have d:t-p*a=0 \/ t-p*a=1 \/ 16 ∣ t-p*a:=by
  by_cases n:t-p*a<0
  .exact .inr (.inr (c n))
  omega
 clear c;unfold tariff;subst p
 interval_cases l <;> norm_num at * <;> split_ifs <;> omega
lemma uA8P (s:Split Y₀)(f:M≠0)(e:∂ M≠0)(R:E)(i:M/∂ M+Y₀/∂ Y₀=R^(16:ℕ))(j:l<4)(c:∂ M=U^(2^l))(a:∂ U≠0)(x:F)(k:ord x M%4<=1) :
 tariff (ord x M) <= ord x ((∂ U/U)^(2^l)):=by
 have un:=nz a;have b:=uAk3 f e x;have d:=uDPn s _ R i (div_ne_zero f e) x;rw[ord_div x f e,c,ord_pow x un,Nat.cast_pow,Nat.cast_ofNat] at b d;rw[ord_pow x (div_ne_zero a un),ord_div x a un,Nat.cast_pow,Nat.cast_ofNat]
 have g:0<l:=by
  by_contra! h
  have zl:l=0:=by omega
  rw[zl,pow_zero,pow_one] at c;apply a;rw[<-c];exact uzS (rationalOdd M)
 exact floor_log g j rfl k (ugV x un a) b d
lemma log_near (s:Split Y₀)(b:∂ f≠0)(j:∂ (Y₀*f)≠0)(i:l<4)(d:∂ (Y₀*f)=U^(2^l))(a:∂ U≠0)(x:F)(e:0<=ord x Y₀)(k:ord x Y₀<=1)(uy:ord x (∂ Y₀)=0)(g:ord x f=0)(m:0<ord x (f+1))(c:tariff (ord x (Y₀*f))<=ord x ((∂ U/U)^(2^l))) :
 max (ord x Y₀+ord x (f+1)-(ord x Y₀+ord x (f+1))%16) (ord x Y₀+ord x (f+1)+2-(ord x Y₀+ord x (f+1)+2)%16-4)<=ord x ((∂ U/U)^(2^l)):=by
 by_cases h:ord x Y₀+ord x (f+1)<14
 .rw[ord_mul x s.nz (nz b),g,_root_.add_zero] at c
  unfold tariff at c;rw[max_le_iff];split_ifs at c <;> omega
 have q:=uDLl s b i d a x e (by omega)
 have z:=near_unit s b x e uy g (by omega)
 rw[d,ord_pow x (nz a),Nat.cast_pow,Nat.cast_ofNat] at z;rw[ord_pow x (div_ne_zero a (nz a)),ord_div x a (nz a),Nat.cast_pow,Nat.cast_ofNat,mul_sub,z,sub_zero];exact q
def Near (a f:E)(x:F) : Prop :=
  0<=ord x a /\ ord x a<=1 /\ ord x (∂ a)=0 /\ ord x f=0 /\ 0<ord x (f+1)
def First (a f T:E) : Prop :=
  (∀x:F,-2*(ord x (a*f)%2)<=ord x T) /\
  ∀x:F,Near a f x -> uAoj (ord x a) (ord x (∂ f/f)) (ord x T)
def Second (a f T:E) : Prop :=
  (∀x:F,tariff (ord x (a*f))<=ord x T) /\
  ∀x:F,Near a f x -> (ord x (∂ f/f)+2*ord x a)%16=0 /\
   max (ord x (f+1)+ord x a-(ord x (f+1)+ord x a)%16) (ord x (f+1)+ord x a+2-(ord x (f+1)+ord x a+2)%16-4)<=ord x T
lemma three (s:Split Y₀)(b:∂ f≠0)(d:∀x:F,ord x (Y₀*f)%4<=1) :
 (∃R:E,∂ (Y₀*f)=R^(2^4)) \/
 ∃ T:E,spatialDegree T<=0 /\ (First Y₀ f T \/ Second Y₀ f T):=by
 have c:=mul_ne_zero s.nz (nz b);rcases u84 (∂ (Y₀*f)) 4 with ⟨R,dr⟩|⟨l,sm,W,dw,de⟩
 .exact Or.inl ⟨R,dr⟩
 have a:∂ (Y₀*f)≠0:=by rw[de];exact pow_ne_zero _ (nz dw)
 right
 rcases u84 (Y₀*f/∂ (Y₀*f)+Y₀/∂ Y₀) 4 with ⟨R,dr⟩|⟨h,hs,U,du,eq⟩
 .have bound:=utG (nz dw) dw
  have e:=div_ne_zero dw (nz dw);have pay:=fun x=>uA8P s c a R dr sm de dw x (d x)
  refine ⟨_,?_,Or.inr ⟨pay,?_⟩⟩
  .rw[udA e]
   exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  rintro x ⟨ey,eu,uy,fu,nh⟩;refine ⟨uA8Q s b a R dr x ey uy fu nh,?_⟩;rw[add_comm (ord x (f+1))];exact log_near s b a sm de dw x ey eu uy fu nh (pay x)
 refine ⟨_,uBDf s c a hs eq du,Or.inl ⟨uAkz s c a hs eq du,?_⟩⟩;rintro x ⟨ey,_,uy,fu,nh⟩;exact ratio_near s b a hs eq du x ey uy fu nh
end ProximityPrize.SubmissionBinaryLower.T60.Z5
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 720000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => algebraMap K L
private lemma uAju {a:K[X]}(b:a≠0) : planeMap a≠0 :=
 (_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr b
lemma extN5 {a:K[X]}(b:a≠0) : ext (planeMap a)≠0 :=
 (_root_.map_ne_zero_iff ext (ext).injective).mpr (uAju b)
lemma z5dy67 : rationalDerivative (ext (A.terminalY B))=(ext (planeMap B.den))^4:=by
 have a (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p];exact CharTwo.add_self_eq_zero _
 have b (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,a]
 have c:(alphaY (C A.eta) B.num B.den).derivative=B.den^4:=by
  simp only[alphaY,derivative_add,derivative_mul,b,derivative_X,a,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 change rationalDerivative (ext (algebraMap K[X] E (alphaY (C A.eta) B.num B.den)))=_;rw[uh8,ufU,c,map_pow,map_pow]
private lemma ratio5 {F:Type*} [Field F] [CharP F 2] {u v a b c:F}(e:a≠0)(f:b≠0)(h:u*b^128=a^4*v+c^128) :
 v / b^128=(u+(c/b)^128)/a^4:=by
 have d:=pow_ne_zero 128 f
 rw[div_pow,div_eq_div_iff d (pow_ne_zero 4 e),add_mul,div_mul_cancel₀ _ d,h,
    add_assoc,CharTwo.add_self_eq_zero,add_zero,mul_comm]
lemma uAX9 (J e:K[X])(r:e≠0)(q:A.secondG B=J^(2^5))(k:B.den=e^(2^5)) :
 Z5.Split (ext (A.terminalY B)):=by
 let g:=ext (planeMap J);let d:=ext (planeMap e);let f:=ext (planeMap (C A.gamma));let i:=ext (A.terminalY B);have an:=extN5 (C_ne_zero.mpr A.gamma_ne);have o:=extN5 r
 have dy:rationalDerivative i=d^128:=by
  dsimp only[i,d];rw[z5dy67,k,map_pow,map_pow,<-pow_mul]
  rfl
 refine ⟨(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B),?_,?_,?_⟩
 .rw[dy]
  exact pow_ne_zero _ o
 .intro l sm
  refine ⟨(d^(2^(6-l)))^2,Z5.uzS _,?_⟩;rw[dy,<-pow_mul,<-pow_mul,show (2:ℕ)^(6-l)*(2*2^l)=128 by interval_cases l <;> decide]
 intro l sm;have m:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator;rw[q,k,<-pow_mul e,<-pow_mul J,show (2:ℕ)^5*4=128 from rfl] at m;have h:=congrArg (fun p:K[X]=>ext (planeMap p)) m
 simp only[map_mul,map_pow,map_add] at h
 have s:i/rationalDerivative i=(ext (planeMap Ndom)+(g/d)^128)/f^4:=by
  rw[dy];apply ratio5 (a:=f) (b:=d) (c:=g) an o;dsimp only[i,NativeAlphaData.terminalY,g,f,d];rw[k];exact h
 obtain ⟨low,high,pos,deg,_,rep⟩:=usP (l+1) (by omega)
 have j:low≠0:=by intro w;rw[w,natDegree_zero] at pos;omega
 obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq ((jK A.gamma)^4) (n:=2^(l+1)) (by positivity)
 let c:=algebraMap L[X] EL (C t)
 have v:c^(2^(l+1))=f^4:=by
  change (algebraMap L[X] EL (C t))^_=(ext (algebraMap K[X] E (C A.gamma)))^4;rw[extend_algebraMap,Polynomial.map_C,<-map_pow,<-map_pow,ht,map_pow,map_pow]
 let V:=(ext (planeMap high)+(g/d)^(2^(6-l)))/c;refine ⟨ext (planeMap low)/f^4,V,div_ne_zero (extN5 j) (pow_ne_zero 4 an),?_,?_,?_⟩
 .intro x
  rw[ord_div x (extN5 j) (pow_ne_zero 4 an),ord_pow x an,uiZ,ucj];simp
 .rw[ufz (extN5 j) (pow_ne_zero 4 an),udA an,
     uec jK _ (uAju j),uec jK _ (uAju (C_ne_zero.mpr A.gamma_ne))]
  simp only[planeMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,sub_zero];rw[pow_succ'] at deg;exact_mod_cast deg
 .rw[s,rep,map_add,map_add,map_pow,map_pow,<-pow_mul V,<-pow_succ' (2:ℕ)]
  dsimp only[V]
  rw[div_pow _ c,v,Z5.cancel_pow,<-pow_mul (g/d),show (2:ℕ)^(6-l)*2^(l+1)=128 by interval_cases l <;> decide,
      <-add_div,add_assoc]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ5Locator67
