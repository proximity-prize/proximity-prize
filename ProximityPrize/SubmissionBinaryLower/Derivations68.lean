import ProximityPrize.SubmissionBinaryLower.WeightedDegree67
import Mathlib.FieldTheory.SplittingField.Construction
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower
namespace ukp
open Polynomial ubi ubw umb ucn
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
section ResultantExpand2
private lemma uCBy {L:Type*} [Field L] [CharP L 2](r:L) :
  Polynomial.expand L 2 (X-C (r ^ 2))=(X-C r) ^ 2:=by
 have h2:(2:Polynomial L)=0:=by
  rw[show (2:Polynomial L)=C (2:L) by
   rw[show (2:Polynomial L)=1+1 by ring,show (2:L)=1+1 by ring,map_add,map_one],
   CharTwo.two_eq_zero,map_zero]
 rw[map_sub,Polynomial.expand_X,Polynomial.expand_C]
 calc
  X ^ 2-C (r ^ 2)=X ^ 2-2*X*C r+C (r ^ 2):=by
    rw[h2,zero_mul,zero_mul,sub_zero,CharTwo.sub_eq_add]
  _=(X-C r) ^ 2:=by rw[map_pow];ring
private lemma uDdf {R:Type*} [CommRing R] [CharP R 2](a b:R) :
  (a+b) ^ 2=a ^ 2+b ^ 2:=by
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 calc
  (a+b) ^ 2=a ^ 2+2*a*b+b ^ 2:=by ring
  _=a ^ 2+b ^ 2:=by rw[h2];ring
private lemma uA9Q {R:Type*} [CommRing R](p:R[X]) :
  (Polynomial.expand R 2 p).natDegree<=2*p.natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro n hn;rw[Polynomial.coeff_expand (by norm_num:0<2)]
 split_ifs with hdiv
 .exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
 .rfl
private lemma uA9P {R:Type*} [CommRing R] [IsDomain R](p:R[X]) :
  (Polynomial.expand R 2 p).natDegree=2*p.natDegree:=by
 by_cases a:p=0
 .simp[a]
 .rw[Polynomial.natDegree_expand,mul_comm]
lemma uAlI {R:Type*} [CommRing R] [IsDomain R] [CharP R 2](i j G:R[X])(b e:ℕ)(ao:2*i.natDegree<=b)(ap:2*j.natDegree+1<=b)(hG:G.natDegree=e) :
  Polynomial.resultant (Polynomial.expand R 2 i+X*Polynomial.expand R 2 j)
    (Polynomial.expand R 2 G) b (2*e) =
   Polynomial.resultant (i ^ 2+X*j ^ 2) G b e:=by
 by_cases aa:G=0
 .subst aa;subst hG;simp
 let K:=FractionRing R;have ac:Function.Injective (algebraMap R K):=IsFractionRing.injective R K
 haveI:CharP K 2:=charP_of_injective_ringHom ac 2
 let c:K[X]:=G.map (algebraMap R K);let L:=(c*Polynomial.expand K 2 c).SplittingField;have ab:Function.Injective (algebraMap K L):=(algebraMap K L).injective
 haveI:CharP L 2:=charP_of_injective_ringHom ab 2
 let φ:R →+* L:=(algebraMap K L).comp (algebraMap R K);have h:Function.Injective φ:=ab.comp ac;apply h;rw[<- Polynomial.resultant_map_map,<- Polynomial.resultant_map_map]
 rw[Polynomial.map_add,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,
  Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_X,
  Polynomial.map_expand,Polynomial.map_expand,Polynomial.map_expand]
 set pe:L[X]:=i.map φ
 set po:L[X]:=j.map φ
 set g:L[X]:=G.map φ
 have d:g≠0:=(Polynomial.map_ne_zero_iff h).mpr aa
 have ah:g.natDegree=e:=by
  dsimp[g];rw[Polynomial.natDegree_map_eq_of_injective h,hG]
 have w:2*pe.natDegree<=b:=by
  dsimp[pe];rw[Polynomial.natDegree_map_eq_of_injective h];exact ao
 have av:2*po.natDegree+1<=b:=by
  dsimp[po];rw[Polynomial.natDegree_map_eq_of_injective h];exact ap
 set f:L[X]:=Polynomial.expand L 2 pe+X*Polynomial.expand L 2 po
 set H:L[X]:=pe ^ 2+X*po ^ 2
 have y:f.natDegree<=b:=by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  .exact (uA9Q pe).trans w
  .by_cases m:po=0
   .simp[m]
   .refine (Polynomial.natDegree_mul_le).trans ?_
    have h1:(X:L[X]).natDegree=1:=Polynomial.natDegree_X;have h2:=uA9Q po;omega
 have x:H.natDegree<=b:=by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  .exact (Polynomial.natDegree_pow_le).trans w
  .by_cases m:po=0
   .simp[m]
   .refine (Polynomial.natDegree_mul_le).trans ?_
    have h1:(X:L[X]).natDegree=1:=Polynomial.natDegree_X;have h2:(po ^ 2).natDegree<=2*po.natDegree:=Polynomial.natDegree_pow_le;omega
 have o:(g*Polynomial.expand L 2 g).Splits:=by
  have hs:=Polynomial.SplittingField.splits (c*Polynomial.expand K 2 c)
  have aq:(c*Polynomial.expand K 2 c).map (algebraMap K L)=g*Polynomial.expand L 2 g:=by
   simp[c,g,φ,Polynomial.map_mul,Polynomial.map_expand,Polynomial.map_map]
  rwa [aq] at hs
 have s:g.Splits:=o.of_dvd (mul_ne_zero d (by
  intro h0;exact d (Polynomial.expand_injective (by norm_num:0<2) (by simpa using h0)))) (dvd_mul_right _ _)
 have ad:(Polynomial.expand L 2 g).Splits:=o.of_dvd (mul_ne_zero d (by
  intro h0;exact d (Polynomial.expand_injective (by norm_num:0<2) (by simpa using h0)))) (dvd_mul_left _ _)
 have am:∀ α∈g.roots,∃ r:L,r ^ 2=α:=by
  intro α hα;have aj:X-C α∣g:=Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots hα)
  have ak:X ^ 2-C α∣Polynomial.expand L 2 g:=by
   rcases aj with ⟨q,hq⟩;refine ⟨Polynomial.expand L 2 q,?_⟩;rw[hq,map_mul,map_sub,Polynomial.expand_X,Polynomial.expand_C]
  have ar:(X ^ 2-C α).Splits:=ad.of_dvd (by
   intro h0;exact d (Polynomial.expand_injective (by norm_num:0<2) (by simpa using h0))) ak
  have ai:(X ^ 2-C α:L[X]).degree≠0:=by
   have aw:(X ^ 2-C α:L[X]).natDegree=2:=by
    rw[sub_eq_add_neg,Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    .exact Polynomial.natDegree_X_pow 2
    .simp[Polynomial.natDegree_X_pow]
   intro h0;have:=Polynomial.natDegree_eq_of_degree_eq_some (n:=0) h0;omega
  obtain ⟨r,hr⟩:=ar.exists_eval_eq_zero ai;refine ⟨r,?_⟩
  simp only[Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
   sub_eq_zero] at hr
  exact hr
 have al:∀ (M:Multiset L),(∀ α∈M,∃ r:L,r ^ 2=α) ->
   Polynomial.resultant f (Polynomial.expand L 2 (M.map fun α=>X-C α).prod) b (2*M.card) =
    Polynomial.resultant H (M.map fun α=>X-C α).prod b M.card:=by
  intro M
  induction M using Multiset.induction_on with
  | empty =>
    intro _;simp
  | cons α M ih =>
    intro hM;obtain ⟨r,hr⟩:=hM α (Multiset.mem_cons_self _ _);have an:∀ β∈M,∃ r':L,r' ^ 2=β:=fun β hβ=>hM β (Multiset.mem_cons_of_mem hβ)
    set Q:L[X]:=(M.map fun β=>X-C β).prod
    have au:Q.Monic:=Polynomial.monic_multiset_prod_of_monic _ _ (fun _ _=>Polynomial.monic_X_sub_C _)
    have l:Q.natDegree=M.card:=by
     dsimp[Q];rw[Polynomial.natDegree_multiset_prod_of_monic _ (fun p hp=>by
      rcases Multiset.mem_map.mp hp with ⟨a,_,rfl⟩;exact Polynomial.monic_X_sub_C a)]
     simp[Polynomial.natDegree_X_sub_C]
    have v:(Polynomial.expand L 2 Q).natDegree=2*M.card:=by
     rw[uA9P,l]
    have k:(X-C α:L[X]).natDegree=1:=Polynomial.natDegree_X_sub_C α
    have t:(Polynomial.expand L 2 (X-C α)).natDegree=2:=by
     rw[uA9P,k]
    rw[Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,map_mul]
    have ag:2*(M.card+1)=(Polynomial.expand L 2 (X-C α)).natDegree+(Polynomial.expand L 2 Q).natDegree:=by
     rw[t,v];omega
    have af:M.card+1=(X-C α:L[X]).natDegree+Q.natDegree:=by
     rw[k,l];omega
    rw[ag,Polynomial.resultant_mul_right f _ _ b y,t,v,
     af,Polynomial.resultant_mul_right H _ _ b x,k,l,ih an]
    congr 1
    rw[<- hr,uCBy r,
     Polynomial.resultant_X_sub_C_pow_right f r b 2 y,
     Polynomial.resultant_X_sub_C_right H b (r ^ 2) x]
    dsimp[f,H]
    simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,
     Polynomial.expand_eval,uDdf,mul_pow,CharTwo.neg_eq,one_pow,one_mul]
 set S:=g.roots
 have z:g=C g.leadingCoeff*(S.map fun α=>X-C α).prod:=s.eq_prod_roots
 have ae:S.card=e:=by rw[<- ah];exact s.natDegree_eq_card_roots.symm
 rw[<- ae]
 conv_lhs=>rw[z,map_mul,Polynomial.expand_C]
 conv_rhs=>rw[z]
 rw[Polynomial.resultant_C_mul_right,Polynomial.resultant_C_mul_right,al S am]
lemma uDHi {R:Type*} [CommRing R] [IsDomain R] [CharP R 2](a G:R[X])(d b:ℕ)(e:a.natDegree<=d)(f:G.natDegree=b) :
  Polynomial.resultant (Polynomial.expand R 2 a) (Polynomial.expand R 2 G) (2*d) (2*b) =
   (Polynomial.resultant a G d b) ^ 2:=by
 by_cases i:d=0
 .subst i
  have h:a=C (a.coeff 0):=Polynomial.eq_C_of_natDegree_le_zero e
  rw[h,Polynomial.expand_C,mul_zero,
   Polynomial.resultant_C_left (Polynomial.expand R 2 G) 0 (2*b) (a.coeff 0),
   Polynomial.resultant_C_left G 0 b (a.coeff 0)]
  simp[pow_mul']
 .have h1:=uAlI a 0 G (2*d) b (by omega) (by simp;omega) f
  have k:Polynomial.expand R 2 (0:R[X])=0:=map_zero _;have j:(0:R[X]) ^ 2=0:=zero_pow (by norm_num)
  rw[k,j,mul_zero,add_zero,add_zero] at h1;rw[h1];obtain ⟨c,hc⟩:=Nat.exists_eq_add_of_le e;have g:2*d=(a.natDegree+a.natDegree)+2*c:=by omega
  rw[sq,g,Polynomial.resultant_add_left_deg (a*a) G (a.natDegree+a.natDegree) b (2*c)
    Polynomial.natDegree_mul_le,
   Polynomial.resultant_mul_left a a G b (le_of_eq f),
   hc,Polynomial.resultant_add_left_deg a G a.natDegree b c le_rfl]
  ring
end ResultantExpand2
section KerDLocalDecomp
variable {F:Type*} [Field F] [CharP F 2]
private lemma uAzk:(2:Polynomial F)=0:=by
 rw[show (2:Polynomial F)=C (2:F) by
  rw[show (2:Polynomial F)=1+1 by ring,show (2:F)=1+1 by ring,map_add,map_one],
  CharTwo.two_eq_zero,map_zero]
private lemma h2_bi:(2:BiPoly F)=0:=by
 rw[show (2:BiPoly F)=C (2:Polynomial F) by
  rw[show (2:BiPoly F)=1+1 by ring,show (2:Polynomial F)=1+1 by ring,map_add,map_one],
  uAzk,map_zero]
private lemma uARd (a b:Polynomial F):(a+b) ^ 2=a ^ 2+b ^ 2:=by
 calc
  (a+b) ^ 2=a ^ 2+2*a*b+b ^ 2:=by ring
  _=a ^ 2+b ^ 2:=by rw[uAzk];ring
private lemma add_sq_bi (a b:BiPoly F):(a+b) ^ 2=a ^ 2+b ^ 2:=by
 calc
  (a+b) ^ 2=a ^ 2+2*a*b+b ^ 2:=by ring
  _=a ^ 2+b ^ 2:=by rw[h2_bi];ring
private lemma uAlt (c:F)(n:ℕ) :
  ((C c+X:Polynomial F) ^ 2) ^ n =
   ∑ l∈Finset.range (n+1),C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l))*X ^ (2*l):=by
 have a:(C c+X:Polynomial F) ^ 2=C (c ^ 2)+X ^ 2:=by
  rw[uARd,<- map_pow]
 rw[a,add_comm,add_pow];apply Finset.sum_congr rfl;intro l _
 rw[<- pow_mul,<- map_pow,mul_assoc,
  show C ((c ^ 2) ^ (n-l))*(Nat.choose n l:Polynomial F) =
   C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l)) by simp[mul_comm],mul_comm]
private lemma uAlu (c:F)(n:ℕ) :
  ((C (C c)+X:BiPoly F) ^ 2) ^ n =
   ∑ l∈Finset.range (n+1),C (C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l)))*X ^ (2*l):=by
 have a:(C (C c)+X:BiPoly F) ^ 2=C (C (c ^ 2))+X ^ 2:=by
  rw[add_sq_bi,<- map_pow,<- map_pow]
 rw[a,add_comm,add_pow];apply Finset.sum_congr rfl;intro l _
 rw[<- pow_mul,<- map_pow,<- map_pow,mul_assoc,
  show C (C ((c ^ 2) ^ (n-l)))*(Nat.choose n l:BiPoly F) =
   C (C ((Nat.choose n l:F)*(c ^ 2) ^ (n-l))) by simp[mul_comm],mul_comm]
private noncomputable def mkEvenBi (B A:ℕ)(c:ℕ -> ℕ -> F):BiPoly F :=
 ∑ b∈Finset.range (B+1),
  C (∑ a∈Finset.range (A+1),C (c a b)*X ^ (2*a))*X ^ b
private lemma uqB (B A:ℕ)(d:ℕ -> ℕ -> F)(j i:ℕ) :
  ((mkEvenBi B A d).coeff j).coeff i =
   if j<=B/\i % 2=0/\i/2<=A then d (i/2) j else 0:=by
 unfold mkEvenBi;rw[udi,udi]
 simp_rw[coeff_C_mul_X_pow]
 by_cases f:j<=B
 .rw[Finset.sum_eq_single j]
  .rw[if_pos rfl,udi]
   simp_rw[coeff_C_mul_X_pow]
   by_cases e:i % 2=0/\i/2<=A
   .rw[Finset.sum_eq_single (i/2)]
    .rw[if_pos (by omega),if_pos ⟨f,e⟩]
    .intro a _ hne;rw[if_neg (by omega)]
    .intro c;exact absurd (Finset.mem_range.mpr (by omega)) c
   .rw[if_neg (by tauto)]
    apply Finset.sum_eq_zero;intro a ha
    have:=Finset.mem_range.mp ha;rw[if_neg (by omega)]
  .intro b _ hne;rw[if_neg hne.symm,coeff_zero]
  .intro c;exact absurd (Finset.mem_range.mpr (by omega)) c
 .rw[if_neg (by tauto)]
  apply Finset.sum_eq_zero;intro b hb
  have:=Finset.mem_range.mp hb;rw[if_neg (by omega),coeff_zero]
private lemma u3z (P:BiPoly F)(j:ℕ) :
  (Polynomial.expand (Polynomial F) 2 P).coeff j =
   if j % 2=0 then P.coeff (j/2) else 0:=by
 rw[Polynomial.coeff_expand (by norm_num:0<2)]
 by_cases h:2∣j
 .have h0:j % 2=0:=Nat.mod_eq_zero_of_dvd h
  rw[if_pos h,if_pos h0]
 .have h0:¬ j % 2=0:=fun hm=>h (Nat.dvd_of_mod_eq_zero hm)
  rw[if_neg h,if_neg h0]
lemma uBQD (f g:BiPoly F)(d e M:ℕ)(i:upY 2 d f)(l:upY 2 e g)(m:M<=2*d)(o:M<=2*e+2) :
  upY 2 M (f ^ 2+X*g ^ 2):=by
 intro j;rw[coeff_add]
 have h:∀ (P:BiPoly F) (n:ℕ),(P ^ 2).coeff n =
   if n % 2=0 then (P.coeff (n/2)) ^ 2 else 0:=by
  intro P n
  induction P using Polynomial.induction_on' generalizing n with
  | add a b ha hb =>
    rw[add_sq_bi,coeff_add,ha,hb,coeff_add];split_ifs
    .rw[uARd]
    .simp
  | monomial k c =>
    simp only[monomial_pow,coeff_monomial]
    by_cases h1:n % 2=0
    .by_cases h2:k=n/2
     .subst h2;simp[h1,show n/2*2=n by omega]
     .simp[h1,h2,show k*2≠n by omega]
    .simp[h1,show k*2≠n by omega]
 apply dvd_add
 .rw[h]
  split_ifs with hj
  .have h1:=i (j/2)
   have h2:X ^ (2*(d-2*(j/2)))∣(f.coeff (j/2)) ^ 2:=by
    rw[pow_mul'];exact pow_dvd_pow_of_dvd h1 2
   exact (pow_dvd_pow X (by omega:M-2*j<=2*(d-2*(j/2)))).trans h2
  .exact dvd_zero _
 .cases j with
  | zero=>rw[coeff_X_mul_zero];exact dvd_zero _
  | succ j' =>
    rw[coeff_X_mul,h];split_ifs with hj'
    .have h1:=l (j'/2)
     have h2:X ^ (2*(e-2*(j'/2)))∣(g.coeff (j'/2)) ^ 2:=by
      rw[pow_mul'];exact pow_dvd_pow_of_dvd h1 2
     exact (pow_dvd_pow X (by omega:M-2*(j'+1)<=2*(e-2*(j'/2)))).trans h2
    .exact dvd_zero _
private lemma uxI (x0 y0 c:F)(a b:ℕ)(i j:ℕ) :
  ((shiftBi x0 y0 (C (C c)*C (X ^ 2) ^ a*(X ^ 2) ^ b)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then
    c*(Nat.choose a (i/2):F)*(x0 ^ 2) ^ (a-i/2) *
     ((Nat.choose b (j/2):F)*(y0 ^ 2) ^ (b-j/2))
   else 0:=by
 rw[ukZ,ukZ,shiftBi_C,uoE,shiftBi_C,uoE,uoE,shiftBi_X];simp only[C_comp,pow_comp,X_comp,<- map_pow,uAlt,uAlu]
 rw[show C (C c) *
   C (∑ l∈Finset.range (a+1),C ((Nat.choose a l:F)*(x0 ^ 2) ^ (a-l))*X ^ (2*l)) *
   (∑ m∈Finset.range (b+1),C (C ((Nat.choose b m:F)*(y0 ^ 2) ^ (b-m)))*X ^ (2*m)) =
   ∑ m∈Finset.range (b+1),
    C (∑ l∈Finset.range (a+1),
     C (c*(Nat.choose a l:F)*(x0 ^ 2) ^ (a-l) *
      ((Nat.choose b m:F)*(y0 ^ 2) ^ (b-m)))*X ^ (2*l))*X ^ (2*m) by
  rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro m _
  rw[<- mul_assoc,<- map_mul,<- map_mul,Finset.mul_sum,Finset.sum_mul];congr 1;congr 1;apply Finset.sum_congr rfl;intro l _
  simp only[map_mul];ring]
 rw[udi,udi];simp_rw[coeff_C_mul_X_pow]
 split_ifs with hij
 .rcases hij with ⟨hi,hj⟩
  by_cases g:j/2<b+1
  .rw[Finset.sum_eq_single (j/2)]
   .rw[if_pos (by omega),udi]
    by_cases f:i/2<a+1
    .rw[Finset.sum_eq_single (i/2)]
     .rw[coeff_C_mul_X_pow,if_pos (by omega)]
     .intro l _ hne;rw[coeff_C_mul_X_pow,if_neg (by omega)]
     .intro d;exact absurd (Finset.mem_range.mpr f) d
    .rw[Nat.choose_eq_zero_of_lt (n:=a) (k:=i/2) (by omega)];simp only[Nat.cast_zero,mul_zero,zero_mul]
     apply Finset.sum_eq_zero;intro l hl';have:=Finset.mem_range.mp hl';rw[coeff_C_mul_X_pow,if_neg (by omega)]
   .intro m _ hne;rw[if_neg (by omega),coeff_zero]
   .intro d;exact absurd (Finset.mem_range.mpr g) d
  .rw[Nat.choose_eq_zero_of_lt (n:=b) (k:=j/2) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
   apply Finset.sum_eq_zero;intro m hm';have:=Finset.mem_range.mp hm';rw[if_neg (by omega),coeff_zero]
 .apply Finset.sum_eq_zero;intro m _
  by_cases e:j=2*m
  .rw[if_pos e,udi];apply Finset.sum_eq_zero;intro l _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
  .rw[if_neg e,coeff_zero]
private lemma uAln (x0 y0 c:F)(a b:ℕ)(i j:ℕ) :
  ((shiftBi x0 y0 (C (C c)*X*C (X ^ 2) ^ a*(X ^ 2) ^ b)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then
    c*y0*(Nat.choose a (i/2):F)*(x0 ^ 2) ^ (a-i/2) *
     ((Nat.choose b (j/2):F)*(y0 ^ 2) ^ (b-j/2))
   else if i % 2=0/\j % 2=1 then
    c*(Nat.choose a (i/2):F)*(x0 ^ 2) ^ (a-i/2) *
     ((Nat.choose b (j/2):F)*(y0 ^ 2) ^ (b-j/2))
   else 0:=by
 have f:C (C c)*X*C (X ^ 2) ^ a*(X ^ 2) ^ b =
   X*(C (C c)*C (X ^ 2) ^ a*(X ^ 2) ^ b):=by ring
 rw[f,ukZ,shiftBi_X,add_mul,coeff_add,coeff_add,
  coeff_C_mul,coeff_C_mul]
 rw[uxI x0 y0 c a b i j]
 cases j with
 | zero =>
   rw[coeff_X_mul_zero];simp only[Nat.zero_mod,zero_ne_one,and_false,↓reduceIte,coeff_zero,add_zero,Nat.zero_div,Nat.sub_zero];split_ifs<;>ring
 | succ j' =>
   rw[coeff_X_mul,uxI x0 y0 c a b i j']
   by_cases hi:i % 2=0
   .by_cases e:(j'+1) % 2=0
    .have d:j' % 2=1:=by omega
     simp only[hi,e,d,and_self,one_ne_zero,and_false,↓reduceIte,add_zero];ring
    .have g:(j'+1) % 2=1:=by omega
     have d:j' % 2=0:=by omega
     have h:j'/2=(j'+1)/2:=by omega
     simp only[hi,e,g,d,one_ne_zero,true_and,and_self,and_false,↓reduceIte,mul_zero,zero_add,h]
   .simp only[hi,false_and,↓reduceIte,mul_zero,add_zero]
private lemma uAW3 (x0 y0 c:F)(a b:ℕ)(i j:ℕ) :
  ((shiftBi x0 y0 (C (C c)*C X*C (X ^ 2) ^ a*(X ^ 2) ^ b)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then
    c*x0*(Nat.choose a (i/2):F)*(x0 ^ 2) ^ (a-i/2) *
     ((Nat.choose b (j/2):F)*(y0 ^ 2) ^ (b-j/2))
   else if i % 2=1/\j % 2=0 then
    c*(Nat.choose a (i/2):F)*(x0 ^ 2) ^ (a-i/2) *
     ((Nat.choose b (j/2):F)*(y0 ^ 2) ^ (b-j/2))
   else 0:=by
 have f:C (C c)*C X*C (X ^ 2) ^ a*(X ^ 2) ^ b =
   C X*(C (C c)*C (X ^ 2) ^ a*(X ^ 2) ^ b):=by ring
 rw[f,ukZ,shiftBi_C,X_comp,coeff_C_mul,add_mul,coeff_add,coeff_C_mul];rw[uxI x0 y0 c a b i j]
 cases i with
 | zero =>
   rw[coeff_X_mul_zero];simp only[Nat.zero_mod,zero_ne_one,false_and,↓reduceIte,add_zero,Nat.zero_div,Nat.sub_zero];split_ifs<;>ring
 | succ i' =>
   rw[coeff_X_mul,uxI x0 y0 c a b i' j]
   by_cases e:j % 2=0
   .by_cases hi:(i'+1) % 2=0
    .have d:i' % 2=1:=by omega
     simp only[hi,d,e,and_self,one_ne_zero,false_and,↓reduceIte,add_zero];ring
    .have g:(i'+1) % 2=1:=by omega
     have d:i' % 2=0:=by omega
     have h:i'/2=(i'+1)/2:=by omega
     simp only[hi,g,d,e,one_ne_zero,and_true,and_self,false_and,↓reduceIte,mul_zero,zero_add,h]
   .simp only[e,and_false,↓reduceIte,mul_zero,add_zero]
private lemma uAB2 {ι:Type*}(S:Finset ι)(x0 y0:F)(g:ι -> BiPoly F) :
  shiftBi x0 y0 (∑ e∈S,g e) = ∑ e∈S,shiftBi x0 y0 (g e):=by
 classical
 induction S using Finset.induction_on with
 | empty=>unfold shiftBi;simp
 | insert a S ha ih=>rw[Finset.sum_insert ha,uwC,ih,Finset.sum_insert ha]
private lemma uqf (x0 y0:F):∀ (a1 b1 a0 b0:ℕ)(c:F),
  (∑ a'∈Finset.range (a1+1),∑ b'∈Finset.range (b1+1),
   (Nat.choose a1 a':F)*(x0 ^ 2) ^ (a1-a') *
    ((Nat.choose b1 b':F)*(y0 ^ 2) ^ (b1-b')) *
    (if a0=a'/\b0=b' then c else 0)) =
  c*((Nat.choose a1 a0:F)*(x0 ^ 2) ^ (a1-a0) *
   ((Nat.choose b1 b0:F)*(y0 ^ 2) ^ (b1-b0))):=by
 intro a1 b1 a0 b0 c
 by_cases a:a0<=a1<;>by_cases b:b0<=b1
 .rw[Finset.sum_eq_single a0,Finset.sum_eq_single b0]
  .simp;ring
  .intro b' _ hne;simp[hne.symm]
  .intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
  .intro a' _ hne;apply Finset.sum_eq_zero;intro b' _;simp[hne.symm]
  .intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
 .rw[Nat.choose_eq_zero_of_lt (n:=b1) (k:=b0) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
  apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' hb'
  have:=Finset.mem_range.mp hb';simp[show b0≠b' by omega]
 .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a0) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
  apply Finset.sum_eq_zero;intro a' ha';apply Finset.sum_eq_zero;intro b' _
  have:=Finset.mem_range.mp ha';simp[show a0≠a' by omega]
 .rw[Nat.choose_eq_zero_of_lt (n:=a1) (k:=a0) (by omega)];simp only[Nat.cast_zero,zero_mul,mul_zero]
  apply Finset.sum_eq_zero;intro a' ha';apply Finset.sum_eq_zero;intro b' _
  have:=Finset.mem_range.mp ha';simp[show a0≠a' by omega]
private lemma uAVI {b a:ℕ}(c:a<2)(h:b+a<=1):
 (b=0/\a=0)\/(b=1/\a=0)\/(b=0/\a=1):=by omega
private lemma u0f {b a:ℕ}(c:a<2)(h:b+a<=2):
 (b=0/\a=0)\/(b=1/\a=0)\/(b=2/\a=0)\/(b=0/\a=1)\/(b=1/\a=1):=by omega
private lemma cpoly_00 (c:F)(a b:ℕ) :
  C (C (C c))*((C (C (X:Polynomial F)) ^ 2) ^ a*(C (X:BiPoly F) ^ 2) ^ b) =
  C (C (C c)*C ((X:Polynomial F) ^ 2) ^ a*((X:BiPoly F) ^ 2) ^ b):=by
  simp only[map_mul,map_pow];ring
private lemma cpoly_10 (c:F)(a b:ℕ) :
  C (C (C c))*((X:ContactPoly F)*(C (C (X:Polynomial F)) ^ 2) ^ a*(C (X:BiPoly F) ^ 2) ^ b) =
  (X:ContactPoly F)*C (C (C c)*C ((X:Polynomial F) ^ 2) ^ a*((X:BiPoly F) ^ 2) ^ b):=by
  simp only[map_mul,map_pow];ring
private lemma cpoly_20 (c:F)(a b:ℕ) :
  C (C (C c))*((X:ContactPoly F)*(X:ContactPoly F)*(C (C (X:Polynomial F)) ^ 2) ^ a*(C (X:BiPoly F) ^ 2) ^ b) =
  (X:ContactPoly F)*((X:ContactPoly F)*C (C (C c)*C ((X:Polynomial F) ^ 2) ^ a*((X:BiPoly F) ^ 2) ^ b)):=by
  simp only[map_mul,map_pow];ring
private lemma cpoly_01 (c:F)(a b:ℕ) :
  C (C (C c))*((C (X:BiPoly F)+C (C (X:Polynomial F))*(X:ContactPoly F))*(C (C (X:Polynomial F)) ^ 2) ^ a*(C (X:BiPoly F) ^ 2) ^ b) =
  C (C (C c)*(X:BiPoly F)*C ((X:Polynomial F) ^ 2) ^ a*((X:BiPoly F) ^ 2) ^ b) +
  (X:ContactPoly F)*C (C (C c)*C (X:Polynomial F)*C ((X:Polynomial F) ^ 2) ^ a*((X:BiPoly F) ^ 2) ^ b):=by
  simp only[map_mul,map_pow,map_add];ring
private lemma cpoly_11 (c:F)(a b:ℕ) :
  C (C (C c))*((X:ContactPoly F)*(C (X:BiPoly F)+C (C (X:Polynomial F))*(X:ContactPoly F))*(C (C (X:Polynomial F)) ^ 2) ^ a*(C (X:BiPoly F) ^ 2) ^ b) =
  (X:ContactPoly F)*C (C (C c)*(X:BiPoly F)*C ((X:Polynomial F) ^ 2) ^ a*((X:BiPoly F) ^ 2) ^ b) +
  (X:ContactPoly F)*((X:ContactPoly F)*C (C (C c)*C (X:Polynomial F)*C ((X:Polynomial F) ^ 2) ^ a*((X:BiPoly F) ^ 2) ^ b)):=by
  simp only[map_mul,map_pow,map_add];ring
lemma uCRn {wY W_F k:ℕ}(n:0<wY)(x0 y0:F)(b:KerDIdx wY W_F 1 -> F)(aG:twOrdGE (∑ e:KerDIdx wY W_F 1,locC (b e)*udF x0 y0 e.1) k) :
  let Fpoly:ContactPoly F:=∑ e:KerDIdx wY W_F 1,cC (b e)*ucS e.1
  ∃ Pe Po:BiPoly F,
   shiftBi x0 y0 (Fpoly.coeff 0)*C X+shiftBi x0 y0 (Fpoly.coeff 1)*X =
    Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po /\
   2*Pe.natDegree<=(Fpoly.coeff 0).natDegree /\
   2*Po.natDegree<=(Fpoly.coeff 1).natDegree /\
   upY 2 (2*k+1) Pe /\
   upY 2 (2*k) Po /\
   upY 2 (4*k+2) (Pe ^ 2+X*Po ^ 2):=by
 intro Fpoly
 let l (a' b':ℕ):F :=
  ∑ e:KerDIdx wY W_F 1,
   if e.1.1=0/\e.1.2.1=0 then
    b e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else if e.1.1=0/\e.1.2.1=1 then
    b e*y0*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 let d (a' b':ℕ):F :=
  ∑ e:KerDIdx wY W_F 1,
   if e.1.1=1/\e.1.2.1=0 then
    b e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else if e.1.1=0/\e.1.2.1=1 then
    b e*x0*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 let o (a' b':ℕ):F :=
  ∑ e:KerDIdx wY W_F 1,
   if e.1.1=0/\e.1.2.1=1 then
    b e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
     ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
   else 0
 have ak:∀ idx:LocalBasisIdx k 1,
   (∑ e:KerDIdx wY W_F 1,b e*ugP k 1 x0 y0 e.1 idx)=0:=by
  apply u4l k 1
  have aB:twOrdGE ((∑ e:KerDIdx wY W_F 1,locC (b e)*udF x0 y0 e.1) -
    ∑ idx:LocalBasisIdx k 1,locC (∑ e:KerDIdx wY W_F 1,b e*ugP k 1 x0 y0 e.1 idx) *
     udE idx.1) k:=by
   have aF:(∑ e:KerDIdx wY W_F 1,locC (b e)*udF x0 y0 e.1) -
     ∑ idx:LocalBasisIdx k 1,locC (∑ e:KerDIdx wY W_F 1,b e*ugP k 1 x0 y0 e.1 idx) *
      udE idx.1 =
     ∑ e:KerDIdx wY W_F 1,locC (b e) *
      (udF x0 y0 e.1 -
       ∑ idx:LocalBasisIdx k 1,locC (ugP k 1 x0 y0 e.1 idx)*udE idx.1):=by
    simp_rw[locC,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly F)]
    apply Finset.sum_congr rfl;intro e _
    have aJ:∀ x y z:LocalPoly F,x*(y-z)=x*y-x*z:=fun x y z =>
     eq_sub_of_add_eq (G:=LocalPoly F) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly F)])
    rw[aJ];refine congrArg₂ (· - ·) rfl ?_
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[aF]
   have au:∀ (S:Finset (KerDIdx wY W_F 1)) (g:KerDIdx wY W_F 1 -> LocalPoly F),
     (∀ e∈S,twOrdGE (g e) k) -> twOrdGE (∑ e∈S,g e) k:=by
    intro S g hg;classical
    induction S using Finset.induction_on with
    | empty=>simp[u3K]
    | insert a S ha ih =>
      rw[Finset.sum_insert ha]
      exact uwI (hg a (Finset.mem_insert_self _ _)) (ih fun y hy=>hg y (Finset.mem_insert_of_mem hy))
   apply au;intro e _
   have s:=(uew wY W_F 1 n e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I k 1 x0 y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 s.1 s.2.1)
  have aA:=uxQ aG aB
  rwa [sub_sub_cancel (G:=LocalPoly F)] at aA
 have c:∀ (q j a' b':ℕ) (idx:LocalBasisIdx k 1),j<2 ->
   ufB k 1 q j a' b' idx=if idx.1=(q,j,a',b') then 1 else 0:=by
  intro q j a' b' idx hj
  cases a' with
  | zero=>rfl
  | succ a'' =>
    unfold ufB
    by_cases an:q+(a''+1)+b'<k
    .simp[show ¬ (q+(a''+1)+b'>=k) by omega,hj]
    .rw[if_pos (by omega)]
     have aK:idx.1≠(q,j,a''+1,b'):=by
      rcases idx with ⟨⟨q',j',a0,b0⟩,hidx⟩
      intro al
      have h2:=((ujg k 1 q' j' a0 b0).mp hidx).2.1
      simp only[Prod.mk.injEq] at al
      rcases al with ⟨rfl,rfl,rfl,rfl⟩
      omega
     simp[aK]
 have ao:∀ a' b',a'+b'<k -> l a' b'=0:=by
  intro a' b' an
  have s:(0,0,a',b')∈uvv k 1 :=
   (ujg k 1 0 0 a' b').mpr ⟨by decide,by omega,Or.inl (by decide)⟩
  let idx:LocalBasisIdx k 1:=⟨(0,0,a',b'),s⟩
  rw[<- ak idx];dsimp[l];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY W_F 1 n k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases uAVI hm.1 hm.2.1 with
   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  .simp only[true_and,↓reduceIte,c 0 0 _ _ idx (by decide),idx,Prod.mk.injEq]
   have f:=uqf x0 y0 a1 b1 a' b' (1:F)
   simp only[one_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at f ⊢
   rw[f];ring
  .simp[c 0 1 _ _ idx (by decide),idx]
  .simp only[true_and,zero_ne_one,one_ne_zero,and_false,false_and,↓reduceIte,
    c 0 0 _ _ idx (by decide),c 0 1 _ _ idx (by decide),c 1 0 _ _ idx (by decide),
    idx,Prod.mk.injEq,Nat.cast_zero,mul_zero,add_zero]
   have f:=uqf x0 y0 a1 b1 a' b' y0
   have ac:∀ u v:ℕ,y0*(if a'=u/\b'=v then (1:F) else 0) =
     if a'=u/\b'=v then y0 else 0:=fun u v=>by split_ifs<;>simp
   simp only[Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ac]
   rw[f];ring
 have ap:∀ a' b',a'+b'<k -> d a' b'=0:=by
  intro a' b' an
  have s:(0,1,a',b')∈uvv k 1 :=
   (ujg k 1 0 1 a' b').mpr ⟨by decide,by omega,Or.inl (by decide)⟩
  let idx:LocalBasisIdx k 1:=⟨(0,1,a',b'),s⟩
  rw[<- ak idx];dsimp[d];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY W_F 1 n k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases uAVI hm.1 hm.2.1 with
   ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  .simp[c 0 0 _ _ idx (by decide),idx]
  .simp only[true_and,↓reduceIte,c 0 1 _ _ idx (by decide),idx,Prod.mk.injEq]
   have f:=uqf x0 y0 a1 b1 a' b' (1:F)
   simp only[one_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at f ⊢
   rw[f];ring
  .simp only[true_and,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte,
    c 0 0 _ _ idx (by decide),c 0 1 _ _ idx (by decide),c 1 0 _ _ idx (by decide),
    idx,Prod.mk.injEq,Nat.cast_zero,mul_zero,zero_add,add_zero]
   have f:=uqf x0 y0 a1 b1 a' b' x0
   have ac:∀ u v:ℕ,x0*(if a'=u/\b'=v then (1:F) else 0) =
     if a'=u/\b'=v then x0 else 0:=fun u v=>by split_ifs<;>simp
   simp only[Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ac]
   rw[f];ring
 have ab:∀ i j,((shiftBi x0 y0 (Fpoly.coeff 0)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then l (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then o (i/2) (j/2)
   else 0:=by
  intro i j
  have aH:Fpoly.coeff 0 = ∑ e:KerDIdx wY W_F 1,
    if e.1.1=0/\e.1.2.1=0 then C (C (b e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=0/\e.1.2.1=1 then C (C (b e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0:=by
   dsimp[Fpoly];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY W_F 1 n k1 r1 b1 a1).mp he
   rcases uAVI hm.1 hm.2.1 with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   .simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     cpoly_00 (b ⟨(0,0,b1,a1),he⟩) a1 b1,coeff_C,if_pos rfl]
   .simp only[one_ne_zero,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     show ∀ (p q r:ContactPoly F),p*(X*q*r)=X*(p*q*r) by intro p q r;simp only[mul_assoc,mul_left_comm p X],coeff_X_mul_zero]
   .simp only[one_ne_zero,and_false,↓reduceIte,true_and];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     cpoly_01 (b ⟨(0,1,b1,a1),he⟩) a1 b1,coeff_add,coeff_C,if_pos rfl,coeff_X_mul_zero,add_zero]
  rw[aH,uAB2,udi,udi]
  have hR:(if i % 2=0/\j % 2=0 then l (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then o (i/2) (j/2) else 0) =
    ∑ e:KerDIdx wY W_F 1,
     if e.1.1=0/\e.1.2.1=0 then
      (if i % 2=0/\j % 2=0 then b e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2)) else 0)
     else if e.1.1=0/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then b e*y0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else if i % 2=0/\j % 2=1 then b e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2)) else 0)
     else 0:=by
   dsimp[l,o];split_ifs<;>first
    | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
    | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
  rw[hR];apply Finset.sum_congr rfl;intro e _
  by_cases m:e.1.1=0/\e.1.2.1=0
  .simp only[m,↓reduceIte]
   exact uxI x0 y0 (b e) e.1.2.2.2 e.1.2.2.1 i j
  .by_cases t:e.1.1=0/\e.1.2.1=1
   .simp only[m,t,↓reduceIte]
    exact uAln x0 y0 (b e) e.1.2.2.2 e.1.2.2.1 i j
   .simp only[m,t,↓reduceIte];simp only[shiftBi,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 have af:∀ i j,((shiftBi x0 y0 (Fpoly.coeff 1)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then d (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then o (i/2) (j/2)
   else 0:=by
  intro i j
  have aI:Fpoly.coeff 1 = ∑ e:KerDIdx wY W_F 1,
    if e.1.1=1/\e.1.2.1=0 then C (C (b e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=0/\e.1.2.1=1 then C (C (b e))*C X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0:=by
   dsimp[Fpoly];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY W_F 1 n k1 r1 b1 a1).mp he
   rcases uAVI hm.1 hm.2.1 with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   .simp only[zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     cpoly_00 (b ⟨(0,0,b1,a1),he⟩) a1 b1,coeff_C,if_neg one_ne_zero]
   .simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     cpoly_10 (b ⟨(1,0,b1,a1),he⟩) a1 b1,coeff_X_mul,coeff_C,if_pos rfl]
   .simp only[zero_ne_one,false_and,↓reduceIte,true_and];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     cpoly_01 (b ⟨(0,1,b1,a1),he⟩) a1 b1,coeff_add,coeff_C,if_neg one_ne_zero,zero_add,coeff_X_mul,coeff_C,if_pos rfl]
  rw[aI,uAB2,udi,udi]
  have hR:(if i % 2=0/\j % 2=0 then d (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then o (i/2) (j/2) else 0) =
    ∑ e:KerDIdx wY W_F 1,
     if e.1.1=1/\e.1.2.1=0 then
      (if i % 2=0/\j % 2=0 then b e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2)) else 0)
     else if e.1.1=0/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then b e*x0*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2))
       else if i % 2=1/\j % 2=0 then b e*(Nat.choose e.1.2.2.2 (i/2):F)*(x0 ^ 2) ^ (e.1.2.2.2-i/2) *
       ((Nat.choose e.1.2.2.1 (j/2):F)*(y0 ^ 2) ^ (e.1.2.2.1-j/2)) else 0)
     else 0:=by
   dsimp[d,o];split_ifs<;>first
    | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
    | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
  rw[hR];apply Finset.sum_congr rfl;intro e _
  by_cases m:e.1.1=1/\e.1.2.1=0
  .simp only[m,↓reduceIte]
   exact uxI x0 y0 (b e) e.1.2.2.2 e.1.2.2.1 i j
  .by_cases t:e.1.1=0/\e.1.2.1=1
   .simp only[m,t,↓reduceIte]
    exact uAW3 x0 y0 (b e) e.1.2.2.2 e.1.2.2.1 i j
   .simp only[m,t,↓reduceIte];simp only[shiftBi,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 have ae:∀ g:BiPoly F,(shiftBi x0 y0 g).natDegree<=g.natDegree:=by
  intro g;unfold shiftBi
  refine natDegree_comp_le.trans ?_
  have h1:(g.map (Polynomial.compRingHom (C x0+X))).natDegree<=g.natDegree:=natDegree_map_le
  have h2:(C (C y0)+X:BiPoly F).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  nlinarith only[h1,h2]
 have ay:∀ a' b',(Fpoly.coeff 0).natDegree/2<b' -> l a' b'=0:=by
  intro a' b' hb
  have h0:=ab (2*a') (2*b')
  have aa:=ae (Fpoly.coeff 0)
  have hz:(shiftBi x0 y0 (Fpoly.coeff 0)).coeff (2*b')=0 :=
   Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at h0;simpa using h0.symm
 have aj:∀ a' b',(Fpoly.coeff 1).natDegree/2<b' -> d a' b'=0:=by
  intro a' b' hb
  have h0:=af (2*a') (2*b')
  have aa:=ae (Fpoly.coeff 1)
  have hz:(shiftBi x0 y0 (Fpoly.coeff 1)).coeff (2*b')=0 :=
   Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at h0;simpa using h0.symm
 have ai:∀ a' b',W_F/2<a' -> l a' b'=0:=by
  intro a' b' ha;dsimp[l];apply Finset.sum_eq_zero;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY W_F 1 n k1 r1 b1 a1).mp he
  have ad:a1<a':=by omega
  split_ifs<;>simp[Nat.choose_eq_zero_of_lt ad]
 have az:∀ a' b',W_F/2<a' -> d a' b'=0:=by
  intro a' b' ha;dsimp[d];apply Finset.sum_eq_zero;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY W_F 1 n k1 r1 b1 a1).mp he
  have ad:a1<a':=by omega
  split_ifs<;>simp[Nat.choose_eq_zero_of_lt ad]
 let Pe:BiPoly F:=C X*mkEvenBi ((Fpoly.coeff 0).natDegree/2) (W_F/2) l
 let Po:BiPoly F:=mkEvenBi ((Fpoly.coeff 1).natDegree/2) (W_F/2) d
 have aw:shiftBi x0 y0 (Fpoly.coeff 0)*C X+shiftBi x0 y0 (Fpoly.coeff 1)*X =
   Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po:=by
  ext j i
  have ax:(X*Polynomial.expand (Polynomial F) 2 Po).coeff j =
    if j=0 then 0 else (Polynomial.expand (Polynomial F) 2 Po).coeff (j-1):=by
   cases j with | zero=>rw[coeff_X_mul_zero];rfl | succ j'=>rw[coeff_X_mul];simp
  have av:(shiftBi x0 y0 (Fpoly.coeff 1)*X).coeff j =
    if j=0 then 0 else (shiftBi x0 y0 (Fpoly.coeff 1)).coeff (j-1):=by
   cases j with | zero=>rw[coeff_mul_X_zero];rfl | succ j'=>rw[coeff_mul_X];simp
  rw[coeff_add,coeff_mul_C,av,coeff_add,coeff_add,ax,
   u3z]
  have hLHS:((shiftBi x0 y0 (Fpoly.coeff 0)).coeff j*X).coeff i +
    (if j=0 then (0:Polynomial F) else (shiftBi x0 y0 (Fpoly.coeff 1)).coeff (j-1)).coeff i =
    (if i=0 then 0 else ((shiftBi x0 y0 (Fpoly.coeff 0)).coeff j).coeff (i-1)) +
    (if j=0 then 0 else ((shiftBi x0 y0 (Fpoly.coeff 1)).coeff (j-1)).coeff i):=by
   congr 1
   .cases i with | zero=>rw[coeff_mul_X_zero];rfl | succ i'=>rw[coeff_mul_X];simp
   .split_ifs<;>simp
  rw[hLHS]
  cases j with
  | zero =>
    simp only[↓reduceIte,add_zero,Nat.zero_mod,Nat.zero_div,coeff_zero]
    dsimp[Pe];rw[coeff_C_mul]
    cases i with
    | zero=>rw[coeff_X_mul_zero];rfl
    | succ i' =>
      rw[coeff_X_mul]
      simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      rw[ab i' 0,uqB]
      simp only[Nat.zero_mod,and_true,zero_ne_one,and_false,↓reduceIte,Nat.zero_div]
      by_cases hi:i' % 2=0
      .rw[if_pos hi];by_cases aa:i'/2<=W_F/2
       .rw[if_pos ⟨Nat.zero_le _,hi,aa⟩]
       .rw[if_neg (by tauto),ai (i'/2) 0 (by omega)]
      .rw[if_neg hi,if_neg (by tauto)]
  | succ j' =>
    simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    rw[af i j']
    by_cases hj:(j'+1) % 2=0
    .rw[if_pos hj,u3z,if_neg (by omega:¬ j' % 2=0),add_zero]
     dsimp[Pe];rw[coeff_C_mul]
     cases i with
     | zero =>
       rw[coeff_X_mul_zero]
       simp only[↓reduceIte,zero_add]
       rw[if_neg (by omega),if_neg (by omega)]
     | succ i' =>
       rw[coeff_X_mul]
       simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
       rw[ab i' (j'+1),uqB]
       have w:j' % 2=1:=by omega
       have aE:(if (i'+1) % 2=0/\j' % 2=0 then d ((i'+1)/2) (j'/2)
         else if (i'+1) % 2=1/\j' % 2=0 then o ((i'+1)/2) (j'/2) else 0)=0:=by
        split_ifs<;>first | rfl | omega
       rw[aE,add_zero]
       by_cases hi:i' % 2=0
       .rw[if_pos ⟨hi,hj⟩]
        by_cases h1:(j'+1)/2<=(Fpoly.coeff 0).natDegree/2
        .by_cases h2:i'/2<=W_F/2
         .rw[if_pos ⟨h1,hi,h2⟩]
         .rw[if_neg (by tauto),ai (i'/2) ((j'+1)/2) (by omega)]
        .rw[if_neg (by tauto),ay (i'/2) ((j'+1)/2) (by omega)]
       .rw[if_neg (by tauto),if_neg (by tauto),if_neg (by tauto)]
    .have w:j' % 2=0:=by omega
     rw[if_neg hj,u3z,if_pos w,zero_add]
     dsimp[Po];rw[uqB]
     cases i with
     | zero =>
       simp only[w,↓reduceIte,zero_add,Nat.zero_mod,zero_ne_one,false_and,eq_self,true_and,Nat.zero_div,zero_le,and_true]
       by_cases h1:j'/2<=(Fpoly.coeff 1).natDegree/2
       .rw[if_pos h1]
       .rw[if_neg h1,aj 0 (j'/2) (by omega)]
     | succ i' =>
       simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
       rw[ab i' (j'+1)]
       by_cases hi:(i'+1) % 2=0
       .have am:i' % 2=1:=by omega
        rw[if_neg (by omega),if_neg (by omega),zero_add,if_pos ⟨hi,w⟩]
        by_cases h1:j'/2<=(Fpoly.coeff 1).natDegree/2
        .by_cases h2:(i'+1)/2<=W_F/2
         .rw[if_pos ⟨h1,hi,h2⟩]
         .rw[if_neg (by tauto),az ((i'+1)/2) (j'/2) (by omega)]
        .rw[if_neg (by tauto),aj ((i'+1)/2) (j'/2) (by omega)]
       .have am:i' % 2=0:=by omega
        have aD:i'/2=(i'+1)/2:=by omega
        have aC:(j'+1)/2=j'/2:=by omega
        rw[if_neg (by omega),if_pos ⟨am,show (j'+1) % 2=1 by omega⟩,
         if_neg (by omega),if_pos ⟨show (i'+1) % 2=1 by omega,w⟩,
         if_neg (by tauto),aD,aC]
        exact CharTwo.add_self_eq_zero _
 have aq:2*Pe.natDegree<=(Fpoly.coeff 0).natDegree:=by
  have aa:Pe.natDegree<=(Fpoly.coeff 0).natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
   ext i;dsimp[Pe];rw[coeff_C_mul]
   cases i with
   | zero=>rw[coeff_X_mul_zero]
   | succ i'=>rw[coeff_X_mul,uqB,if_neg (by omega)]
  omega
 have ar:2*Po.natDegree<=(Fpoly.coeff 1).natDegree:=by
  have aa:Po.natDegree<=(Fpoly.coeff 1).natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
   ext i;dsimp[Po];rw[uqB];simp[show ¬ j<=(Fpoly.coeff 1).natDegree/2 by omega]
  omega
 have ag:upY 2 (2*k+1) Pe:=by
  intro j;rw[X_pow_dvd_iff];intro i hi
  dsimp[Pe];rw[coeff_C_mul]
  cases i with
  | zero=>rw[coeff_X_mul_zero]
  | succ i' =>
    rw[coeff_X_mul]
    simp only[uqB]
    split_ifs with h
    .exact ao (i'/2) j (by omega)
    .rfl
 have ah:upY 2 (2*k) Po:=by
  intro j;rw[X_pow_dvd_iff];intro i hi
  dsimp[Po];rw[uqB]
  split_ifs with h
  .exact ap (i/2) j (by omega)
  .rfl
 exact ⟨Pe,Po,aw,aq,ar,ag,ah,
  uBQD Pe Po (2*k+1) (2*k) (4*k+2) ag ah (by omega) (by omega)⟩
private lemma uBkM (Fpoly:ContactPoly F)(k W_F:ℕ)(x0 y0:F):∀ (A0 A1 A2 C0 C1:ℕ -> ℕ -> F),
   (∀ i j,((shiftBi x0 y0 (Fpoly.coeff 0)).coeff j).coeff i =
    if i % 2=0/\j % 2=0 then A0 (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then C0 (i/2) (j/2) else 0) ->
   (∀ i j,((shiftBi x0 y0 (Fpoly.coeff 1)).coeff j).coeff i =
    if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then C0 (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then C1 (i/2) (j/2) else 0) ->
   (∀ i j,((shiftBi x0 y0 (Fpoly.coeff 2)).coeff j).coeff i =
    if i % 2=0/\j % 2=0 then A2 (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then C1 (i/2) (j/2) else 0) ->
   (∀ a' b',(Fpoly.coeff 0).natDegree/2<b' -> A0 a' b'=0) ->
   (∀ a' b',(Fpoly.coeff 1).natDegree/2<b' -> A1 a' b'=0) ->
   (∀ a' b',(Fpoly.coeff 2).natDegree/2<b' -> A2 a' b'=0) ->
   (∀ a' b',W_F/2<a' -> A0 a' b'=0/\A1 a' b'=0/\A2 a' b'=0) ->
   (∀ a0,a0<k -> A0 a0 0=0) ->
   (∀ b0,b0<k -> A2 0 b0=0) ->
   (∀ a0 b0,a0+b0+1<k -> A0 a0 (b0+1)+A2 (a0+1) b0=0) ->
   (∀ a0 b0,a0+b0<k -> A1 a0 b0=0) ->
   ∃ Pe Po:BiPoly F,
    shiftBi x0 y0 (Fpoly.coeff 0)*C (X ^ 2) +
     shiftBi x0 y0 (Fpoly.coeff 1)*(C X*X) +
     shiftBi x0 y0 (Fpoly.coeff 2)*X ^ 2 =
     Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po /\
    2*Pe.natDegree <= max (Fpoly.coeff 0).natDegree ((Fpoly.coeff 2).natDegree+2) /\
    2*Po.natDegree<=(Fpoly.coeff 1).natDegree /\
    upY 2 (2*k+2) Pe /\
    upY 2 (2*k+1) Po /\
    upY 2 (4*k+4) (Pe ^ 2+X*Po ^ 2):=by
  intro A0 A1 A2 C0 C1 hshift_f0 hshift_f1 hshift_f2 hA0_b hA1_b hA2_b hA_a hA0_0_zero hA2_0_zero hA0A2_zero hA1_zero
  let Pe:BiPoly F :=
   C (X ^ 2)*mkEvenBi ((Fpoly.coeff 0).natDegree/2) (W_F/2) A0 +
   X*mkEvenBi ((Fpoly.coeff 2).natDegree/2) (W_F/2) A2
  let Po:BiPoly F :=
   C X*mkEvenBi ((Fpoly.coeff 1).natDegree/2) (W_F/2) A1
  have o:shiftBi x0 y0 (Fpoly.coeff 0)*C (X ^ 2) +
    shiftBi x0 y0 (Fpoly.coeff 1)*(C X*X) +
    shiftBi x0 y0 (Fpoly.coeff 2)*X ^ 2 =
    Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po:=by
   ext j i
   have s:(((shiftBi x0 y0 (Fpoly.coeff 0)*C (X ^ 2)).coeff j).coeff i) =
     if 2 <= i then ((shiftBi x0 y0 (Fpoly.coeff 0)).coeff j).coeff (i-2) else 0:=by
    rw[coeff_mul_C,mul_comm,coeff_X_pow_mul']
   have t:(((shiftBi x0 y0 (Fpoly.coeff 1)*(C X*X)).coeff j).coeff i) =
     if 1 <= i/\1<=j then ((shiftBi x0 y0 (Fpoly.coeff 1)).coeff (j-1)).coeff (i-1) else 0:=by
    rw[<- mul_assoc]
    cases j with
    | zero=>rw[coeff_mul_X_zero,coeff_zero];simp
    | succ j' =>
      rw[coeff_mul_X,coeff_mul_C]
      cases i with
      | zero=>rw[coeff_mul_X_zero];simp
      | succ i'=>rw[coeff_mul_X];simp
   have v:(((shiftBi x0 y0 (Fpoly.coeff 2)*X ^ 2).coeff j).coeff i) =
     if 2<=j then ((shiftBi x0 y0 (Fpoly.coeff 2)).coeff (j-2)).coeff i else 0:=by
    rw[mul_comm,coeff_X_pow_mul'];split_ifs<;>simp
   have p:(X*Polynomial.expand (Polynomial F) 2 Po).coeff j =
     if j=0 then 0 else (Polynomial.expand (Polynomial F) 2 Po).coeff (j-1):=by
    cases j with | zero=>rw[coeff_X_mul_zero];rfl | succ j'=>rw[coeff_X_mul];simp
   rw[coeff_add,coeff_add,coeff_add,coeff_add,s,t,v,coeff_add,coeff_add,
    p,u3z]
   have g:∀ j0 i0,(Pe.coeff j0).coeff i0 =
     (if i0 % 2=0/\2 <= i0 then A0 (i0/2-1) j0 else 0) +
     (if i0 % 2=0/\1<=j0 then A2 (i0/2) (j0-1) else 0):=by
    intro j0 i0;dsimp[Pe]
    simp only[coeff_add,coeff_C_mul,coeff_X_pow_mul']
    apply congrArg₂ (· + ·)
    .split_ifs with h1 h2
     .rw[uqB]
      have q:(i0-2)/2=i0/2-1:=by omega
      rw[q]
      by_cases ha:i0/2-1<=W_F/2
      .by_cases b:j0<=(Fpoly.coeff 0).natDegree/2
       .rw[if_pos ⟨b,by omega,ha⟩]
       .rw[if_neg (by tauto),hA0_b _ _ (by omega)]
      .rw[if_neg (by tauto),(hA_a _ _ (by omega)).1]
     .rw[uqB,if_neg (by omega)]
     .omega
     .rfl
    .cases j0 with
     | zero=>rw[coeff_X_mul_zero,coeff_zero];simp
     | succ j0' =>
       rw[coeff_X_mul]
       simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,le_add_iff_nonneg_left,zero_le,and_true,
        uqB]
       by_cases a:i0 % 2=0
       .rw[if_pos a]
        by_cases ha:i0/2<=W_F/2
        .by_cases b:j0'<=(Fpoly.coeff 2).natDegree/2
         .rw[if_pos ⟨b,a,ha⟩]
         .rw[if_neg (by tauto),hA2_b _ _ (by omega)]
        .rw[if_neg (by tauto),(hA_a _ _ (by omega)).2.2]
       .rw[if_neg a,if_neg (by tauto)]
   have l:∀ j0 i0,(Po.coeff j0).coeff i0 =
     if i0 % 2=1 then A1 (i0/2) j0 else 0:=by
    intro j0 i0;dsimp[Po];rw[coeff_C_mul]
    cases i0 with
    | zero=>rw[coeff_X_mul_zero];simp
    | succ i0' =>
      rw[coeff_X_mul]
      simp only[uqB]
      by_cases a:(i0'+1) % 2=1
      .rw[if_pos a]
       have hd:i0'/2=(i0'+1)/2:=by omega
       rw[hd]
       by_cases ha:(i0'+1)/2<=W_F/2
       .by_cases b:j0<=(Fpoly.coeff 1).natDegree/2
        .rw[if_pos ⟨b,by omega,ha⟩]
        .rw[if_neg (by tauto),hA1_b _ _ (by omega)]
       .rw[if_neg (by tauto),(hA_a _ _ (by omega)).2.1]
      .rw[if_neg a,if_neg (by omega)]
   rcases (show (i % 2=0/\j % 2=0)\/(i % 2=1/\j % 2=0) \/
     (i % 2=0/\j % 2=1)\/(i % 2=1/\j % 2=1) by omega) with
    ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩ | ⟨hi,hj⟩
   ·
    rw[if_pos hj]
    have d:(if j=0 then (0:Polynomial F) else (Polynomial.expand (Polynomial F) 2 Po).coeff (j-1)).coeff i=0:=by
     cases j with
     | zero=>simp
     | succ j'=>simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel];rw[u3z,if_neg (by omega),coeff_zero]
    rw[d,add_zero,g (j/2) i]
    have r:(if 1 <= i/\1<=j then ((shiftBi x0 y0 (Fpoly.coeff 1)).coeff (j-1)).coeff (i-1) else 0)=0:=by
     split_ifs with h1
     .rw[hshift_f1];split_ifs<;>first | rfl | omega
     .rfl
    rw[r,add_zero]
    apply congrArg₂ (· + ·)
    .split_ifs with h1 h2
     .rw[hshift_f0,if_pos (by omega)];congr 1<;>omega
     .omega
     .omega
     .rfl
    .split_ifs with h1 h2
     .rw[hshift_f2,if_pos (by omega)];congr 1<;>omega
     .omega
     .omega
     .rfl
   ·
    rw[if_pos hj]
    have d:(if j=0 then (0:Polynomial F) else (Polynomial.expand (Polynomial F) 2 Po).coeff (j-1)).coeff i=0:=by
     cases j with
     | zero=>simp
     | succ j'=>simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel];rw[u3z,if_neg (by omega),coeff_zero]
    rw[d,add_zero,g (j/2) i]
    simp only[show ¬ i % 2=0 by omega,false_and,↓reduceIte,add_zero]
    have h1:(if 2 <= i then ((shiftBi x0 y0 (Fpoly.coeff 0)).coeff j).coeff (i-2) else 0)=0:=by
     split_ifs with h;· rw[hshift_f0];split_ifs<;>first | rfl | omega
     .rfl
    rw[h1,zero_add]
    by_cases y:2<=j
    .rw[if_pos ⟨by omega,by omega⟩,if_pos y,hshift_f1,hshift_f2]
     rw[if_neg (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega)]
     rw[show (i-1)/2=i/2 by omega,show (j-1)/2=(j-2)/2 by omega]
     exact CharTwo.add_self_eq_zero _
    .have w:j=0:=by omega
     subst w;simp
   ·
    rw[if_neg (by omega:¬ j % 2=0),coeff_zero,zero_add]
    have x:1<=j:=by omega
    cases j with
    | zero=>omega
    | succ j' =>
      simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,u3z,
       show j' % 2=0 by omega,l,show ¬ i % 2=1 by omega]
      have h3:(if 2<=j'+1 then ((shiftBi x0 y0 (Fpoly.coeff 2)).coeff (j'+1-2)).coeff i else 0)=0:=by
       split_ifs with h;· rw[hshift_f2];split_ifs<;>first | rfl | omega
       .rfl
      rw[h3,add_zero]
      by_cases c:2 <= i
      .rw[if_pos c,if_pos ⟨by omega,x⟩,hshift_f0,hshift_f1]
       rw[if_neg (by omega),if_pos (by omega),if_neg (by omega),if_pos (by omega)]
       rw[show (i-2)/2=(i-1)/2 by omega,show (j'+1)/2=j'/2 by omega]
       exact CharTwo.add_self_eq_zero _
      .have a:i=0:=by omega
       subst a;simp
   ·
    rw[if_neg (by omega:¬ j % 2=0),coeff_zero,zero_add]
    cases j with
    | zero=>omega
    | succ j' =>
      simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,u3z,
       show j' % 2=0 by omega,l,hi]
      have h1:(if 2 <= i then ((shiftBi x0 y0 (Fpoly.coeff 0)).coeff (j'+1)).coeff (i-2) else 0)=0:=by
       split_ifs with h;· rw[hshift_f0];split_ifs<;>first | rfl | omega
       .rfl
      have h3:(if 2<=j'+1 then ((shiftBi x0 y0 (Fpoly.coeff 2)).coeff (j'+1-2)).coeff i else 0)=0:=by
       split_ifs with h;· rw[hshift_f2];split_ifs<;>first | rfl | omega
       .rfl
      rw[h1,h3,zero_add,add_zero,if_pos ⟨by omega,by omega⟩,hshift_f1,if_pos (by omega)]
      rw[show (i-1)/2=i/2 by omega]
  have m:2*Pe.natDegree <= max (Fpoly.coeff 0).natDegree ((Fpoly.coeff 2).natDegree+2):=by
   have z:Pe.natDegree <= max ((Fpoly.coeff 0).natDegree/2) ((Fpoly.coeff 2).natDegree/2+1):=by
    rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
    ext i;dsimp[Pe];simp only[coeff_add,coeff_C_mul,coeff_X_pow_mul']
    have h1:(if 2 <= i then ((mkEvenBi ((Fpoly.coeff 0).natDegree/2) (W_F/2) A0).coeff j).coeff (i-2) else 0)=0:=by
     split_ifs with h;· rw[uqB,if_neg (by omega)]
     .rfl
    have h2:((X*mkEvenBi ((Fpoly.coeff 2).natDegree/2) (W_F/2) A2).coeff j).coeff i=0:=by
     cases j with | zero=>rw[coeff_X_mul_zero,coeff_zero] | succ j'=>rw[coeff_X_mul,uqB,if_neg (by omega)]
    rw[h1,h2,add_zero]
   omega
  have n:2*Po.natDegree<=(Fpoly.coeff 1).natDegree:=by
   have z:Po.natDegree<=(Fpoly.coeff 1).natDegree/2:=by
    rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
    ext i;dsimp[Po];rw[coeff_C_mul]
    cases i with | zero=>rw[coeff_X_mul_zero] | succ i'=>rw[coeff_X_mul,uqB,if_neg (by omega)]
   omega
  have e:upY 2 (2*k+2) Pe:=by
   intro j;rw[X_pow_dvd_iff];intro i hi
   dsimp[Pe];simp only[coeff_add,coeff_C_mul,coeff_X_pow_mul']
   by_cases aa:i % 2=0
   .by_cases c:2 <= i
    .cases j with
     | zero =>
       rw[coeff_X_mul_zero]
       simp only[c,↓reduceIte,coeff_zero,add_zero,uqB]
       split_ifs with h
       .exact hA0_0_zero ((i-2)/2) (by omega)
       .rfl
     | succ j' =>
       rw[coeff_X_mul]
       simp only[c,↓reduceIte,uqB]
       have h1:(if j'+1<=(Fpoly.coeff 0).natDegree/2/\(i-2) % 2=0/\(i-2)/2<=W_F/2 then
         A0 ((i-2)/2) (j'+1) else 0)=A0 (i/2-1) (j'+1):=by
        rw[show (i-2)/2=i/2-1 by omega]
        split_ifs with h
        .rfl
        .symm;by_cases b:j'+1<=(Fpoly.coeff 0).natDegree/2
         .exact (hA_a _ _ (by omega)).1
         .exact hA0_b _ _ (by omega)
       have h2:(if j'<=(Fpoly.coeff 2).natDegree/2/\i % 2=0/\i/2<=W_F/2 then
         A2 (i/2) j' else 0)=A2 (i/2) j':=by
        split_ifs with h
        .rfl
        .symm;by_cases b:j'<=(Fpoly.coeff 2).natDegree/2
         .exact (hA_a _ _ (by omega)).2.2
         .exact hA2_b _ _ (by omega)
       rw[h1,h2,show i/2=(i/2-1)+1 by omega]
       exact hA0A2_zero (i/2-1) j' (by omega)
    .have a:i=0:=by omega
     subst a
     rw[if_neg (by omega),zero_add]
     cases j with
     | zero=>rw[coeff_X_mul_zero,coeff_zero]
     | succ j' =>
       rw[coeff_X_mul]
       simp only[uqB]
       split_ifs with h
       .exact hA2_0_zero j' (by omega)
       .rfl
   .have h1:(if 2 <= i then ((mkEvenBi ((Fpoly.coeff 0).natDegree/2) (W_F/2) A0).coeff j).coeff (i-2) else 0)=0:=by
     split_ifs with h;· rw[uqB,if_neg (by omega)]
     .rfl
    have h2:((X*mkEvenBi ((Fpoly.coeff 2).natDegree/2) (W_F/2) A2).coeff j).coeff i=0:=by
     cases j with | zero=>rw[coeff_X_mul_zero,coeff_zero] | succ j'=>rw[coeff_X_mul,uqB,if_neg (by omega)]
    rw[h1,h2,add_zero]
  have f:upY 2 (2*k+1) Po:=by
   intro j;rw[X_pow_dvd_iff];intro i hi
   dsimp[Po];rw[coeff_C_mul]
   cases i with
   | zero=>rw[coeff_X_mul_zero]
   | succ i' =>
     rw[coeff_X_mul]
     simp only[uqB]
     split_ifs with h
     .exact hA1_zero (i'/2) j (by omega)
     .rfl
  exact ⟨Pe,Po,o,m,n,e,f,
   uBQD Pe Po (2*k+2) (2*k+1) (4*k+4) e f (by omega) (by omega)⟩
lemma uAUX {wY W_F k:ℕ}(h:0<wY)(x0 y0:F)(d:KerDIdx wY W_F 2 -> F)(aC:twOrdGE (∑ e:KerDIdx wY W_F 2,locC (d e)*udF x0 y0 e.1) k) :
  let Fpoly:ContactPoly F:=∑ e:KerDIdx wY W_F 2,cC (d e)*ucS e.1
  biMultGE x0 y0 (Fpoly.coeff 0) (2*k-2) /\
  biMultGE x0 y0 (Fpoly.coeff 1) (2*k-1) /\
  biMultGE x0 y0 (Fpoly.coeff 2) (2*k-2) /\
  ∃ Pe Po:BiPoly F,
   shiftBi x0 y0 (Fpoly.coeff 0)*C (X ^ 2) +
    shiftBi x0 y0 (Fpoly.coeff 1)*(C X*X) +
    shiftBi x0 y0 (Fpoly.coeff 2)*X ^ 2 =
    Polynomial.expand (Polynomial F) 2 Pe+X*Polynomial.expand (Polynomial F) 2 Po /\
   2*Pe.natDegree <= max (Fpoly.coeff 0).natDegree ((Fpoly.coeff 2).natDegree+2) /\
   2*Po.natDegree<=(Fpoly.coeff 1).natDegree /\
   upY 2 (2*k+2) Pe /\
   upY 2 (2*k+1) Po /\
   upY 2 (4*k+4) (Pe ^ 2+X*Po ^ 2):=by
 intro Fpoly
 let c (e:KerDIdx wY W_F 2) (a' b':ℕ):F :=
  d e*(Nat.choose e.1.2.2.2 a':F)*(x0 ^ 2) ^ (e.1.2.2.2-a') *
   ((Nat.choose e.1.2.2.1 b':F)*(y0 ^ 2) ^ (e.1.2.2.1-b'))
 let t (a' b':ℕ):F:=∑ e:KerDIdx wY W_F 2,
  if e.1.1=0/\e.1.2.1=0 then c e a' b'
  else if e.1.1=0/\e.1.2.1=1 then y0*c e a' b' else 0
 let A1 (a' b':ℕ):F:=∑ e:KerDIdx wY W_F 2,
  if e.1.1=1/\e.1.2.1=0 then c e a' b'
  else if e.1.1=0/\e.1.2.1=1 then x0*c e a' b'
  else if e.1.1=1/\e.1.2.1=1 then y0*c e a' b' else 0
 let m (a' b':ℕ):F:=∑ e:KerDIdx wY W_F 2,
  if e.1.1=2/\e.1.2.1=0 then c e a' b'
  else if e.1.1=1/\e.1.2.1=1 then x0*c e a' b' else 0
 let v (a' b':ℕ):F:=∑ e:KerDIdx wY W_F 2,
  if e.1.1=0/\e.1.2.1=1 then c e a' b' else 0
 let w (a' b':ℕ):F:=∑ e:KerDIdx wY W_F 2,
  if e.1.1=1/\e.1.2.1=1 then c e a' b' else 0
 have aa:∀ idx:LocalBasisIdx k 2,
   (∑ e:KerDIdx wY W_F 2,d e*ugP k 2 x0 y0 e.1 idx)=0:=by
  apply u4l k 2
  have ax:twOrdGE ((∑ e:KerDIdx wY W_F 2,locC (d e)*udF x0 y0 e.1) -
    ∑ idx:LocalBasisIdx k 2,locC (∑ e:KerDIdx wY W_F 2,d e*ugP k 2 x0 y0 e.1 idx) *
     udE idx.1) k:=by
   have f:(∑ e:KerDIdx wY W_F 2,locC (d e)*udF x0 y0 e.1) -
     ∑ idx:LocalBasisIdx k 2,locC (∑ e:KerDIdx wY W_F 2,d e*ugP k 2 x0 y0 e.1 idx) *
      udE idx.1 =
     ∑ e:KerDIdx wY W_F 2,locC (d e) *
      (udF x0 y0 e.1 -
       ∑ idx:LocalBasisIdx k 2,locC (ugP k 2 x0 y0 e.1 idx)*udE idx.1):=by
    simp_rw[locC,map_sum,Finset.sum_mul]
    rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly F)]
    apply Finset.sum_congr rfl;intro e _
    have aH:∀ x y z:LocalPoly F,x*(y-z)=x*y-x*z:=fun x y z =>
     eq_sub_of_add_eq (G:=LocalPoly F) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly F)])
    rw[aH];refine congrArg₂ (· - ·) rfl ?_
    refine (Finset.sum_congr rfl fun idx _=>?_).trans (Finset.mul_sum _ _ _).symm
    simp only[map_mul,mul_assoc]
   rw[f]
   have aq:∀ (S:Finset (KerDIdx wY W_F 2)) (g:KerDIdx wY W_F 2 -> LocalPoly F),
     (∀ e∈S,twOrdGE (g e) k) -> twOrdGE (∑ e∈S,g e) k:=by
    intro S g hg;classical
    induction S using Finset.induction_on with
    | empty=>simp[u3K]
    | insert a S ha ih =>
      rw[Finset.sum_insert ha]
      exact uwI (hg a (Finset.mem_insert_self _ _)) (ih fun y hy=>hg y (Finset.mem_insert_of_mem hy))
   apply aq;intro e _
   have an:=(uew wY W_F 2 h e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
   simpa using ulc (unY _)
    (u1I k 2 x0 y0 e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 an.1 an.2.1)
  have aw:=uxQ aC ax
  rwa [sub_sub_cancel (G:=LocalPoly F)] at aw
 have b:∀ (q j a' b':ℕ) (idx:LocalBasisIdx k 2),j<2 ->
   ufB k 2 q j a' b' idx=if idx.1=(q,j,a',b') then 1 else 0:=by
  intro q j a' b' idx hj
  cases a' with
  | zero=>rfl
  | succ a'' =>
    unfold ufB
    by_cases o:q+(a''+1)+b'<k
    .simp[show ¬ (q+(a''+1)+b'>=k) by omega,hj]
    .rw[if_pos (by omega)]
     have aI:idx.1≠(q,j,a''+1,b'):=by
      rcases idx with ⟨⟨q',j',a0,b0⟩,hidx⟩
      intro n
      have h2:=((ujg k 2 q' j' a0 b0).mp hidx).2.1
      simp only[Prod.mk.injEq] at n
      rcases n with ⟨rfl,rfl,rfl,rfl⟩
      omega
     simp[aI]
 have l:∀ (a' b':ℕ) (idx:LocalBasisIdx k 2),
   ufB k 2 0 2 a' b' idx =
    match a' with
    | 0=>if idx.1=(0,2,0,b') then 1 else 0
    | a''+1 =>
      if a''+1+b'<k then
       (if idx.1=(0,0,a'',b'+1) then 1 else 0) +
       (if idx.1=(2,0,a'',b') then 1 else 0)
      else 0:=by
  intro a' b' idx
  cases a' with
  | zero=>rfl
  | succ a'' =>
    unfold ufB
    dsimp only
    by_cases o:a''+1+b'<k
    .rw[if_neg (by omega),if_neg (by omega),b 0 0 a'' (b'+1) idx (by decide),
      b 2 0 a'' b' idx (by decide),if_pos o]
    .rw[if_pos (by omega),if_neg o]
 have ak:∀ a0 b0,a0+b0<k -> A1 a0 b0=0:=by
  intro a0 b0 o
  let idx:LocalBasisIdx k 2:=⟨(0,1,a0,b0),
   (ujg k 2 0 1 a0 b0).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<- aa idx];dsimp[A1,c];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY W_F 2 h k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases u0f hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp only[zero_ne_one,false_and,↓reduceIte,b 0 0 _ _ idx (by decide),idx,
    Prod.mk.injEq,one_ne_zero,and_false,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
  .simp only[true_and,↓reduceIte,b 0 1 _ _ idx (by decide),idx,Prod.mk.injEq]
   have h1:=uqf x0 y0 a1 b1 a0 b0 (1:F)
   simp only[one_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at h1 ⊢
   rw[h1];ring
  .simp only[show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide,false_and,↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' _
   rw[l];cases a'<;>simp[idx]
  .simp only[zero_ne_one,false_and,true_and,↓reduceIte,
    b 0 0 _ _ idx (by decide),b 0 1 _ _ idx (by decide),b 1 0 _ _ idx (by decide),
    idx,Prod.mk.injEq,one_ne_zero,Nat.cast_zero,mul_zero,zero_add,add_zero,Nat.cast_ite,Nat.cast_one]
   have h1:=uqf x0 y0 a1 b1 a0 b0 x0
   have f:∀ a' b',x0*(if a0=a'/\b0=b' then (1:F) else 0) =
     if a0=a'/\b0=b' then x0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[f];rw[h1];ring
  .simp only[one_ne_zero,and_false,false_and,true_and,↓reduceIte]
   have h0:∀ a' b',ufB k 2 0 2 a' b' idx=0:=fun a' b'=>by
    rw[l];cases a'<;>simp[idx]
   simp_rw[b 0 1 _ _ idx (by decide),h0,b 1 1 _ _ idx (by decide)]
   simp only[idx,Prod.mk.injEq,true_and,zero_ne_one,false_and,↓reduceIte,
    Nat.cast_zero,mul_zero,add_zero,Nat.cast_ite,Nat.cast_one]
   have h1:=uqf x0 y0 a1 b1 a0 b0 y0
   have f:∀ a' b',y0*(if a0=a'/\b0=b' then (1:F) else 0) =
     if a0=a'/\b0=b' then y0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[f];rw[h1];ring
 have al:∀ a0 b0,a0+b0+1<k -> v a0 b0=0:=by
  intro a0 b0 o
  let idx:LocalBasisIdx k 2:=⟨(1,0,a0,b0),
   (ujg k 2 1 0 a0 b0).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<- aa idx];dsimp[v,c];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY W_F 2 h k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases u0f hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp[b 0 0 _ _ idx (by decide),idx]
  .simp[b 0 1 _ _ idx (by decide),idx]
  .simp only[show (2:ℕ)≠0 by decide,false_and,↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' _
   rw[l];cases a'<;>simp[idx]
  .simp only[true_and,↓reduceIte,
    b 0 0 _ _ idx (by decide),b 0 1 _ _ idx (by decide),b 1 0 _ _ idx (by decide),
    idx,Prod.mk.injEq,one_ne_zero,false_and,Nat.cast_zero,mul_zero,zero_add,Nat.cast_ite,Nat.cast_one]
   have h1:=uqf x0 y0 a1 b1 a0 b0 (1:F)
   simp only[one_mul] at h1;rw[h1];ring
  .simp only[one_ne_zero,false_and,↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' _
   have h0:ufB k 2 0 2 a' b' idx=0:=by rw[l];cases a'<;>simp[idx]
   rw[b 0 1 _ _ idx (by decide),h0,b 1 1 _ _ idx (by decide)];simp[idx]
 have am:∀ a0 b0,a0+b0+1<k -> w a0 b0=0:=by
  intro a0 b0 o
  let idx:LocalBasisIdx k 2:=⟨(1,1,a0,b0),
   (ujg k 2 1 1 a0 b0).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<- aa idx];dsimp[w,c];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY W_F 2 h k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases u0f hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp[b 0 0 _ _ idx (by decide),idx]
  .simp[b 0 1 _ _ idx (by decide),idx]
  .simp only[show (2:ℕ)≠1 by decide,false_and,↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' _
   rw[l];cases a'<;>simp[idx]
  .simp[b 0 0 _ _ idx (by decide),b 0 1 _ _ idx (by decide),b 1 0 _ _ idx (by decide),idx]
  .simp only[true_and,↓reduceIte]
   have h0:∀ a' b',ufB k 2 0 2 a' b' idx=0:=fun a' b'=>by
    rw[l];cases a'<;>simp[idx]
   simp_rw[b 0 1 _ _ idx (by decide),h0,b 1 1 _ _ idx (by decide)]
   simp only[idx,Prod.mk.injEq,one_ne_zero,false_and,true_and,↓reduceIte,
    Nat.cast_zero,mul_zero,zero_add,Nat.cast_ite,Nat.cast_one]
   have h1:=uqf x0 y0 a1 b1 a0 b0 (1:F)
   simp only[one_mul] at h1;rw[h1];ring
 have aj:∀ b0,b0<k -> m 0 b0=0:=by
  intro b0 o
  let idx:LocalBasisIdx k 2:=⟨(0,2,0,b0),
   (ujg k 2 0 2 0 b0).mpr ⟨by decide,by omega,Or.inr rfl⟩⟩
  rw[<- aa idx];dsimp[m,c];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY W_F 2 h k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases u0f hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp[b 0 0 _ _ idx (by decide),idx]
  .simp[b 0 1 _ _ idx (by decide),idx]
  .simp only[true_and,false_and,and_false,zero_ne_one,one_ne_zero,
    show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,show (1:ℕ)≠2 by decide,↓reduceIte]
   have h2:∀ a' b',((ufB k 2 0 2 a' b' idx:ℕ):F) =
     if 0=a'/\b0=b' then 1 else 0:=fun a' b'=>by
    rw[l];cases a' with
    | zero=>simp[idx]
    | succ a'' =>
      simp only[idx,Prod.mk.injEq,show (0:ℕ)≠2 by decide,show (2:ℕ)≠0 by decide,
       Nat.zero_ne_add_one,false_and,and_false,↓reduceIte,Nat.cast_zero]
      split_ifs<;>simp
   simp_rw[h2];have h1:=uqf x0 y0 a1 b1 0 b0 (1:F)
   simp only[one_mul] at h1;rw[h1];simp only[Nat.choose_zero_right,Nat.sub_zero,<- pow_mul,mul_comm 2 _];ring
  .simp[b 0 0 _ _ idx (by decide),b 0 1 _ _ idx (by decide),b 1 0 _ _ idx (by decide),idx]
  .simp only[true_and,false_and,and_false,zero_ne_one,one_ne_zero,
    show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,show (1:ℕ)≠2 by decide,↓reduceIte]
   have h2:∀ a' b',((ufB k 2 0 2 a' b' idx:ℕ):F) =
     if 0=a'/\b0=b' then 1 else 0:=fun a' b'=>by
    rw[l];cases a' with
    | zero=>simp[idx]
    | succ a'' =>
      simp only[idx,Prod.mk.injEq,show (0:ℕ)≠2 by decide,show (2:ℕ)≠0 by decide,
       Nat.zero_ne_add_one,false_and,and_false,↓reduceIte,Nat.cast_zero]
      split_ifs<;>simp
   simp_rw[b 0 1 _ _ idx (by decide),h2,b 1 1 _ _ idx (by decide)]
   simp only[idx,Prod.mk.injEq,show (2:ℕ)≠1 by decide,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte,
    Nat.cast_zero,mul_zero,zero_add,add_zero]
   have f:∀ a' b',x0*(if 0=a'/\b0=b' then (1:F) else 0) =
     if 0=a'/\b0=b' then x0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[f];rw[uqf x0 y0 a1 b1 0 b0 x0];simp only[Nat.choose_zero_right,Nat.sub_zero,<- pow_mul,mul_comm 2 _];ring
 have ag:∀ a0 b0,a0+b0+2<k -> m (a0+1) b0=0:=by
  intro a0 b0 o
  let idx:LocalBasisIdx k 2:=⟨(2,0,a0,b0),
   (ujg k 2 2 0 a0 b0).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<- aa idx];dsimp[m,c];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY W_F 2 h k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases u0f hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp[b 0 0 _ _ idx (by decide),idx]
  .simp[b 0 1 _ _ idx (by decide),idx]
  .simp only[true_and,↓reduceIte]
   have h2:∀ a' b',((ufB k 2 0 2 a' b' idx:ℕ):F) =
     if a0+1=a'/\b0=b' then 1 else 0:=fun a' b'=>by
    rw[l];cases a' with
    | zero=>simp[idx]
    | succ a'' =>
      simp only[idx,Prod.mk.injEq,show (2:ℕ)≠0 by decide,false_and,↓reduceIte,zero_add,
       Nat.add_right_cancel_iff]
      by_cases n:a0=a''/\b0=b'
      .rcases n with ⟨rfl,rfl⟩;simp only[show a0+1+b0<k by omega,↓reduceIte,and_self,Nat.cast_one]
      .simp only[n,and_false,false_and,true_and,↓reduceIte,ite_self,Nat.cast_zero]
   simp_rw[h2];have h1:=uqf x0 y0 a1 b1 (a0+1) b0 (1:F)
   simp only[one_mul] at h1;rw[h1];ring
  .simp[b 0 0 _ _ idx (by decide),b 0 1 _ _ idx (by decide),b 1 0 _ _ idx (by decide),idx]
  .simp only[true_and,false_and,and_false,zero_ne_one,one_ne_zero,
    show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,show (1:ℕ)≠2 by decide,↓reduceIte]
   have h2:∀ a' b',((ufB k 2 0 2 a' b' idx:ℕ):F) =
     if a0+1=a'/\b0=b' then 1 else 0:=fun a' b'=>by
    rw[l];cases a' with
    | zero=>simp[idx]
    | succ a'' =>
      simp only[idx,Prod.mk.injEq,show (2:ℕ)≠0 by decide,false_and,↓reduceIte,zero_add,
       Nat.add_right_cancel_iff]
      by_cases n:a0=a''/\b0=b'
      .rcases n with ⟨rfl,rfl⟩;simp only[show a0+1+b0<k by omega,↓reduceIte,and_self,Nat.cast_one]
      .simp only[n,and_false,false_and,true_and,↓reduceIte,ite_self,Nat.cast_zero]
   simp_rw[b 0 1 _ _ idx (by decide),h2,b 1 1 _ _ idx (by decide)]
   simp only[idx,Prod.mk.injEq,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,zero_ne_one,one_ne_zero,
    false_and,and_false,↓reduceIte,Nat.cast_zero,mul_zero,zero_add,add_zero]
   have f:∀ a' b',x0*(if a0+1=a'/\b0=b' then (1:F) else 0) =
     if a0+1=a'/\b0=b' then x0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[f];rw[uqf x0 y0 a1 b1 (a0+1) b0 x0];ring
 have ai:∀ a0,a0<k -> t a0 0=0:=by
  intro a0 o
  let idx:LocalBasisIdx k 2:=⟨(0,0,a0,0),
   (ujg k 2 0 0 a0 0).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<- aa idx];dsimp[t,c];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY W_F 2 h k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  rcases u0f hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp only[true_and,false_and,and_false,zero_ne_one,one_ne_zero,↓reduceIte,
    b 0 0 _ _ idx (by decide),idx,Prod.mk.injEq,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
   have h1:=uqf x0 y0 a1 b1 a0 0 (1:F);simp only[one_mul] at h1;rw[h1]
   simp only[Nat.choose_zero_right,Nat.sub_zero,<- pow_mul,mul_comm 2 _];ring
  .simp[b 0 1 _ _ idx (by decide),idx]
  .simp only[show (2:ℕ)≠0 by decide,false_and,↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' _
   rw[l];cases a' with
   | zero=>simp[idx]
   | succ a'' =>
     simp only[idx,Prod.mk.injEq,show (0:ℕ)≠2 by decide,Nat.zero_ne_add_one,
      false_and,and_false,↓reduceIte,Nat.cast_zero]
     split_ifs<;>simp
  .simp only[true_and,zero_ne_one,one_ne_zero,and_false,false_and,↓reduceIte,
    b 0 0 _ _ idx (by decide),b 0 1 _ _ idx (by decide),b 1 0 _ _ idx (by decide),
    idx,Prod.mk.injEq,Nat.cast_zero,mul_zero,add_zero,Nat.cast_ite,Nat.cast_one]
   have f:∀ a' b',y0*(if a0=a'/\0=b' then (1:F) else 0) =
     if a0=a'/\0=b' then y0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[f];rw[uqf x0 y0 a1 b1 a0 0 y0]
   simp only[Nat.choose_zero_right,Nat.sub_zero,<- pow_mul,mul_comm 2 _];ring
  .simp only[one_ne_zero,false_and,↓reduceIte]
   symm;rw[mul_eq_zero];right;apply Finset.sum_eq_zero;intro a' _;apply Finset.sum_eq_zero;intro b' _
   have h2:ufB k 2 0 2 a' b' idx=0:=by
    rw[l];cases a' with
    | zero=>simp[idx]
    | succ a'' =>
      simp only[idx,Prod.mk.injEq,show (0:ℕ)≠2 by decide,Nat.zero_ne_add_one,
       false_and,and_false,↓reduceIte]
      split_ifs<;>simp
   rw[b 0 1 _ _ idx (by decide),h2,b 1 1 _ _ idx (by decide)];simp[idx]
 have ah:∀ a0 b0,a0+b0+1<k -> t a0 (b0+1)+m (a0+1) b0=0:=by
  intro a0 b0 o
  let idx:LocalBasisIdx k 2:=⟨(0,0,a0,b0+1),
   (ujg k 2 0 0 a0 (b0+1)).mpr ⟨by decide,by omega,Or.inl (by decide)⟩⟩
  rw[<- aa idx];dsimp[t,m,c];rw[<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
  have hm:=(uew wY W_F 2 h k1 r1 b1 a1).mp he
  unfold ugP;dsimp only
  have h2:∀ a' b',((ufB k 2 0 2 a' b' idx:ℕ):F) =
    if a0+1=a'/\b0=b' then 1 else 0:=fun a' b'=>by
   rw[l];cases a' with
   | zero=>simp[idx]
   | succ a'' =>
     simp only[idx,Prod.mk.injEq,show (0:ℕ)≠2 by decide,false_and,↓reduceIte,add_zero,
      Nat.add_right_cancel_iff]
     by_cases n:a0=a''/\b0=b'
     .rcases n with ⟨rfl,rfl⟩;simp only[show a0+1+b0<k by omega,↓reduceIte,and_self,Nat.cast_one]
     .simp only[n,and_false,false_and,true_and,↓reduceIte,ite_self,Nat.cast_zero]
  rcases u0f hm.1 hm.2.1 with
   ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  .simp only[true_and,show (0:ℕ)≠2 by decide,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte,add_zero,
    b 0 0 _ _ idx (by decide),idx,Prod.mk.injEq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
   have h1:=uqf x0 y0 a1 b1 a0 (b0+1) (1:F);simp only[one_mul] at h1;rw[h1];ring
  .simp[b 0 1 _ _ idx (by decide),idx]
  .simp only[show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,false_and,true_and,↓reduceIte,zero_add]
   simp_rw[h2];have h1:=uqf x0 y0 a1 b1 (a0+1) b0 (1:F)
   simp only[one_mul] at h1;rw[h1];ring
  .simp only[true_and,show (0:ℕ)≠2 by decide,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte,add_zero,
    b 0 0 _ _ idx (by decide),b 0 1 _ _ idx (by decide),b 1 0 _ _ idx (by decide),
    idx,Prod.mk.injEq,Nat.cast_zero,mul_zero,Nat.cast_ite,Nat.cast_one]
   have f:∀ a' b',y0*(if a0=a'/\b0+1=b' then (1:F) else 0) =
     if a0=a'/\b0+1=b' then y0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[f];rw[uqf x0 y0 a1 b1 a0 (b0+1) y0];ring
  .simp only[one_ne_zero,zero_ne_one,show (1:ℕ)≠2 by decide,false_and,and_false,true_and,↓reduceIte,zero_add]
   simp_rw[b 0 1 _ _ idx (by decide),h2,b 1 1 _ _ idx (by decide)]
   simp only[idx,Prod.mk.injEq,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte,Nat.cast_zero,mul_zero,zero_add,add_zero]
   have f:∀ a' b',x0*(if a0+1=a'/\b0=b' then (1:F) else 0) =
     if a0+1=a'/\b0=b' then x0 else 0:=fun a' b'=>by split_ifs<;>ring
   simp_rw[f];rw[uqf x0 y0 a1 b1 (a0+1) b0 x0];ring
 have ap:∀ a0 b0,a0+b0+1<k -> t a0 b0=0:=by
  intro a0 b0 o
  cases b0 with
  | zero=>exact ai a0 (by omega)
  | succ b0' =>
    have hsum:=ah a0 b0' (by omega)
    have hA2:=ag a0 b0' (by omega)
    rw[hA2,add_zero] at hsum;exact hsum
 have ac:∀ i j,((shiftBi x0 y0 (Fpoly.coeff 0)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then t (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then v (i/2) (j/2) else 0:=by
  intro i j
  have aE:Fpoly.coeff 0 = ∑ e:KerDIdx wY W_F 2,
    if e.1.1=0/\e.1.2.1=0 then C (C (d e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=0/\e.1.2.1=1 then C (C (d e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0:=by
   dsimp[Fpoly];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY W_F 2 h k1 r1 b1 a1).mp he
   rcases u0f hm.1 hm.2.1 with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   .simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     cpoly_00 (d ⟨(0,0,b1,a1),he⟩) a1 b1,
     coeff_C,if_pos rfl]
   .simp only[one_ne_zero,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     show ∀ (p q r:ContactPoly F),p*(X*q*r)=X*(p*q*r) by intro p q r;simp only[mul_assoc,mul_left_comm p X],coeff_X_mul_zero]
   .simp only[show (2:ℕ)≠0 by decide,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,mul_one,sq,
     show ∀ (p q r:ContactPoly F),p*(X*X*q*r)=X*(p*X*q*r) by intro p q r;simp only[mul_assoc,mul_left_comm p X],coeff_X_mul_zero]
   .simp only[zero_ne_one,one_ne_zero,and_false,false_and,true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     cpoly_01 (d ⟨(0,1,b1,a1),he⟩) a1 b1,
     coeff_add,coeff_C,if_pos rfl,coeff_X_mul_zero,add_zero]
   .simp only[one_ne_zero,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_one,
     show ∀ (p q r s:ContactPoly F),p*(X*q*r*s)=X*(p*q*r*s) by intro p q r s;simp only[mul_assoc,mul_left_comm p X],coeff_X_mul_zero]
  rw[aE,uAB2,udi,udi]
  have hR:(if i % 2=0/\j % 2=0 then t (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then v (i/2) (j/2) else 0) =
    ∑ e:KerDIdx wY W_F 2,
     if e.1.1=0/\e.1.2.1=0 then (if i % 2=0/\j % 2=0 then c e (i/2) (j/2) else 0)
     else if e.1.1=0/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then y0*c e (i/2) (j/2)
       else if i % 2=0/\j % 2=1 then c e (i/2) (j/2) else 0)
     else 0:=by
   dsimp[t,v];split_ifs<;>first
    | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
    | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
  rw[hR];apply Finset.sum_congr rfl;intro e _
  have hm:=(uew wY W_F 2 h e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rcases (show (e.1.1=0/\e.1.2.1=0)\/(e.1.1=1/\e.1.2.1=0)\/(e.1.1=2/\e.1.2.1=0)\/(e.1.1=0/\e.1.2.1=1)\/(e.1.1=1/\e.1.2.1=1) by omega) with
   ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  .simp only[h1,h2,true_and,↓reduceIte]
   simpa [c] using uxI x0 y0 (d e) e.1.2.2.2 e.1.2.2.1 i j
  .simp only[h1,h2,one_ne_zero,zero_ne_one,false_and,and_false,↓reduceIte];simp only[shiftBi,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,show (2:ℕ)≠0 by decide,false_and,↓reduceIte];simp only[shiftBi,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,one_ne_zero,zero_ne_one,and_false,true_and,↓reduceIte]
   rw[uAln];dsimp[c];split_ifs<;>ring
  .simp only[h1,h2,one_ne_zero,false_and,↓reduceIte];simp only[shiftBi,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
 have ad:∀ i j,((shiftBi x0 y0 (Fpoly.coeff 1)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then v (i/2) (j/2)
   else if i % 2=0/\j % 2=1 then w (i/2) (j/2) else 0:=by
  intro i j
  have aF:Fpoly.coeff 1 = ∑ e:KerDIdx wY W_F 2,
    if e.1.1=1/\e.1.2.1=0 then C (C (d e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=0/\e.1.2.1=1 then C (C (d e))*C X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=1/\e.1.2.1=1 then C (C (d e))*X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0:=by
   dsimp[Fpoly];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY W_F 2 h k1 r1 b1 a1).mp he
   rcases u0f hm.1 hm.2.1 with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   .simp only[zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     cpoly_00 (d ⟨(0,0,b1,a1),he⟩) a1 b1,
     coeff_C,if_neg one_ne_zero]
   .simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     cpoly_10 (d ⟨(1,0,b1,a1),he⟩) a1 b1,
     coeff_X_mul,coeff_C,if_pos rfl]
   .simp only[show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide,false_and,↓reduceIte]
    unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,mul_one,sq,
     show ∀ (p q r:ContactPoly F),p*(X*X*q*r)=X*(X*(p*q*r)) by intro p q r;simp only[mul_assoc,mul_left_comm p X],
     coeff_X_mul,coeff_X_mul_zero]
   .simp only[zero_ne_one,false_and,true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     cpoly_01 (d ⟨(0,1,b1,a1),he⟩) a1 b1,
     coeff_add,coeff_C,if_neg one_ne_zero,zero_add,coeff_X_mul,coeff_C,if_pos rfl]
   .simp only[one_ne_zero,and_false,false_and,true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_one,
     cpoly_11 (d ⟨(1,1,b1,a1),he⟩) a1 b1,
     coeff_add,coeff_X_mul,coeff_C,if_pos rfl,coeff_X_mul,coeff_X_mul_zero,add_zero]
  rw[aF,uAB2,udi,udi]
  have hR:(if i % 2=0/\j % 2=0 then A1 (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then v (i/2) (j/2)
    else if i % 2=0/\j % 2=1 then w (i/2) (j/2) else 0) =
    ∑ e:KerDIdx wY W_F 2,
     if e.1.1=1/\e.1.2.1=0 then (if i % 2=0/\j % 2=0 then c e (i/2) (j/2) else 0)
     else if e.1.1=0/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then x0*c e (i/2) (j/2)
       else if i % 2=1/\j % 2=0 then c e (i/2) (j/2) else 0)
     else if e.1.1=1/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then y0*c e (i/2) (j/2)
       else if i % 2=0/\j % 2=1 then c e (i/2) (j/2) else 0)
     else 0:=by
   dsimp[A1,v,w];split_ifs<;>first
    | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
    | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
  rw[hR];apply Finset.sum_congr rfl;intro e _
  have hm:=(uew wY W_F 2 h e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rcases (show (e.1.1=0/\e.1.2.1=0)\/(e.1.1=1/\e.1.2.1=0)\/(e.1.1=2/\e.1.2.1=0)\/(e.1.1=0/\e.1.2.1=1)\/(e.1.1=1/\e.1.2.1=1) by omega) with
   ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  .simp only[h1,h2,zero_ne_one,one_ne_zero,false_and,and_false,↓reduceIte];simp only[shiftBi,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,true_and,↓reduceIte]
   simpa [c] using uxI x0 y0 (d e) e.1.2.2.2 e.1.2.2.1 i j
  .simp only[h1,h2,show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide,false_and,↓reduceIte];simp only[shiftBi,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,zero_ne_one,one_ne_zero,false_and,true_and,↓reduceIte]
   rw[uAW3];dsimp[c];split_ifs<;>ring
  .simp only[h1,h2,one_ne_zero,zero_ne_one,and_false,false_and,true_and,↓reduceIte]
   rw[uAln];dsimp[c];split_ifs<;>ring
 have ae:∀ i j,((shiftBi x0 y0 (Fpoly.coeff 2)).coeff j).coeff i =
   if i % 2=0/\j % 2=0 then m (i/2) (j/2)
   else if i % 2=1/\j % 2=0 then w (i/2) (j/2) else 0:=by
  intro i j
  have aG:Fpoly.coeff 2 = ∑ e:KerDIdx wY W_F 2,
    if e.1.1=2/\e.1.2.1=0 then C (C (d e))*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else if e.1.1=1/\e.1.2.1=1 then C (C (d e))*C X*C (X ^ 2) ^ e.1.2.2.2*(X ^ 2) ^ e.1.2.2.1
    else 0:=by
   dsimp[Fpoly];rw[udi];apply Finset.sum_congr rfl;intro ⟨⟨k1,r1,b1,a1⟩,he⟩ _
   have hm:=(uew wY W_F 2 h k1 r1 b1 a1).mp he
   rcases u0f hm.1 hm.2.1 with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   .simp only[show (0:ℕ)≠2 by decide,zero_ne_one,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_zero,one_mul,one_mul,
     cpoly_00 (d ⟨(0,0,b1,a1),he⟩) a1 b1,
     coeff_C,if_neg (by omega)]
   .simp only[show (1:ℕ)≠2 by decide,zero_ne_one,false_and,and_false,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_zero,mul_one,
     cpoly_10 (d ⟨(1,0,b1,a1),he⟩) a1 b1,
     coeff_X_mul,coeff_C,if_neg one_ne_zero]
   .simp only[true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,mul_one,sq,
     cpoly_20 (d ⟨(2,0,b1,a1),he⟩) a1 b1,
     coeff_X_mul,coeff_X_mul,coeff_C,if_pos rfl]
   .simp only[show (0:ℕ)≠2 by decide,zero_ne_one,false_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_zero,pow_one,one_mul,
     cpoly_01 (d ⟨(0,1,b1,a1),he⟩) a1 b1,
     coeff_add,coeff_C,if_neg (by omega),zero_add,coeff_X_mul,coeff_C,if_neg one_ne_zero]
   .simp only[show (1:ℕ)≠2 by decide,false_and,true_and,↓reduceIte];unfold ucS cC cR cY cX;dsimp only
    rw[pow_one,pow_one,
     cpoly_11 (d ⟨(1,1,b1,a1),he⟩) a1 b1,
     coeff_add,coeff_X_mul,coeff_C,if_neg one_ne_zero,zero_add,coeff_X_mul,coeff_X_mul,coeff_C,if_pos rfl]
  rw[aG,uAB2,udi,udi]
  have hR:(if i % 2=0/\j % 2=0 then m (i/2) (j/2)
    else if i % 2=1/\j % 2=0 then w (i/2) (j/2) else 0) =
    ∑ e:KerDIdx wY W_F 2,
     if e.1.1=2/\e.1.2.1=0 then (if i % 2=0/\j % 2=0 then c e (i/2) (j/2) else 0)
     else if e.1.1=1/\e.1.2.1=1 then
      (if i % 2=0/\j % 2=0 then x0*c e (i/2) (j/2)
       else if i % 2=1/\j % 2=0 then c e (i/2) (j/2) else 0)
     else 0:=by
   dsimp[m,w];split_ifs<;>first
    | (apply Finset.sum_congr rfl;intro e _;split_ifs<;>first | rfl | omega)
    | (symm;apply Finset.sum_eq_zero;intro e _;split_ifs<;>first | rfl | omega)
  rw[hR];apply Finset.sum_congr rfl;intro e _
  have hm:=(uew wY W_F 2 h e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  rcases (show (e.1.1=0/\e.1.2.1=0)\/(e.1.1=1/\e.1.2.1=0)\/(e.1.1=2/\e.1.2.1=0)\/(e.1.1=0/\e.1.2.1=1)\/(e.1.1=1/\e.1.2.1=1) by omega) with
   ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  .simp only[h1,h2,show (0:ℕ)≠2 by decide,zero_ne_one,false_and,↓reduceIte];simp only[shiftBi,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,show (1:ℕ)≠2 by decide,zero_ne_one,false_and,and_false,↓reduceIte];simp only[shiftBi,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,true_and,↓reduceIte]
   simpa [c] using uxI x0 y0 (d e) e.1.2.2.2 e.1.2.2.1 i j
  .simp only[h1,h2,show (0:ℕ)≠2 by decide,zero_ne_one,false_and,↓reduceIte];simp only[shiftBi,Polynomial.map_zero,Polynomial.zero_comp,coeff_zero]
  .simp only[h1,h2,show (1:ℕ)≠2 by decide,false_and,true_and,↓reduceIte]
   rw[uAW3];dsimp[c];split_ifs<;>ring
 have az:biMultGE x0 y0 (Fpoly.coeff 0) (2*k-2):=by
  intro i j hij;rw[ac];split_ifs with h1 h2
  .exact ap (i/2) (j/2) (by omega)
  .exact al (i/2) (j/2) (by omega)
  .rfl
 have aA:biMultGE x0 y0 (Fpoly.coeff 1) (2*k-1):=by
  intro i j hij;rw[ad];split_ifs with h1 h2 h3
  .exact ak (i/2) (j/2) (by omega)
  .exact al (i/2) (j/2) (by omega)
  .exact am (i/2) (j/2) (by omega)
  .rfl
 have aB:biMultGE x0 y0 (Fpoly.coeff 2) (2*k-2):=by
  intro i j hij;rw[ae];split_ifs with h1 h2
  .cases ha:i/2 with
   | zero=>exact aj (j/2) (by omega)
   | succ a''=>exact ag a'' (j/2) (by omega)
  .exact am (i/2) (j/2) (by omega)
  .rfl
 have ab:∀ g:BiPoly F,(shiftBi x0 y0 g).natDegree<=g.natDegree:=by
  intro g;unfold shiftBi
  refine natDegree_comp_le.trans ?_
  have h1:(g.map (Polynomial.compRingHom (C x0+X))).natDegree<=g.natDegree:=natDegree_map_le
  have h2:(C (C y0)+X:BiPoly F).natDegree<=1:=(natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  nlinarith only[h1,h2]
 have ar:∀ a' b',(Fpoly.coeff 0).natDegree/2<b' -> t a' b'=0:=by
  intro a' b' hb;have h0:=ac (2*a') (2*b');have ao:=ab (Fpoly.coeff 0)
  have hz:(shiftBi x0 y0 (Fpoly.coeff 0)).coeff (2*b')=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at h0;simpa using h0.symm
 have au:∀ a' b',(Fpoly.coeff 1).natDegree/2<b' -> A1 a' b'=0:=by
  intro a' b' hb;have h0:=ad (2*a') (2*b');have ao:=ab (Fpoly.coeff 1)
  have hz:(shiftBi x0 y0 (Fpoly.coeff 1)).coeff (2*b')=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at h0;simpa using h0.symm
 have av:∀ a' b',(Fpoly.coeff 2).natDegree/2<b' -> m a' b'=0:=by
  intro a' b' hb;have h0:=ae (2*a') (2*b');have ao:=ab (Fpoly.coeff 2)
  have hz:(shiftBi x0 y0 (Fpoly.coeff 2)).coeff (2*b')=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw[hz,coeff_zero] at h0;simpa using h0.symm
 have ay:∀ a' b',W_F/2<a' -> t a' b'=0/\A1 a' b'=0/\m a' b'=0:=by
  intro a' b' ha
  have af:∀ e:KerDIdx wY W_F 2,c e a' b'=0:=fun ⟨⟨k1,r1,b1,a1⟩,he⟩=>by
   have hm:=(uew wY W_F 2 h k1 r1 b1 a1).mp he
   have aD:a1<a':=by omega
   dsimp[c];simp[Nat.choose_eq_zero_of_lt aD]
  exact ⟨Finset.sum_eq_zero fun e _=>by split_ifs<;>simp[af e],
   Finset.sum_eq_zero fun e _=>by split_ifs<;>simp[af e],
   Finset.sum_eq_zero fun e _=>by split_ifs<;>simp[af e]⟩
 obtain ⟨Pe,Po,h1,h2,h3,h4,h5,h6⟩:=uBkM Fpoly k W_F x0 y0 t A1 m v w
  ac ad ae ar au av ay ai aj ah ak
 exact ⟨az,aA,aB,Pe,Po,h1,h2,h3,h4,h5,h6⟩
end KerDLocalDecomp
end ukp
end ProximityPrize.SubmissionBinaryLower
