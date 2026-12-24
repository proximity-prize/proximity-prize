import ProximityPrize.SubmissionBinaryLower.FlexJetCover63
set_option Elab.async false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5400
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove B6401KerDOrders B6407Prefix
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
private theorem jetRoot63 {G T:BiPoly L} {j:ℕ} {Q R:L[X]} {v:E}
  (pr:T.map (evalRingHom 0)≠0) (td:T.natDegree≤5)
  (je:G=C (X^j)*T) (jl:j<5) (qn:Q.eval 0≠0)
  (ve:φ Q*v=φ R) (hv:high 5 (V(v) G)):
  R.eval 0/Q.eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
 have dv:X^5∣X^j*form T 5 R Q:=by
  apply unpoly
  have eq:φ (X^j*form T 5 R Q)=φ Q^5*V(v) G:=by
   rw[map_mul,frmRat T 5 td (by intro z;apply qn;rw[z,eval_zero]) ve,je,map_mul]
   rw[show V(v) (C (X^j))=φ (X^j) from eval₂_C _ _]
   exact mul_left_comm _ _ _
  rw[eq]
  have a:=((high.basic Q).pow 5).mul hv
  simpa only [zero_mul,mul_zero,zero_add] using a
 have w: X^j*X∣X^j*form T 5 R Q:=by
  rw[←pow_succ];exact (pow_dvd_pow _ jl).trans dv
 have zm:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp w
 rw[X_dvd_iff,coeff_zero_eq_eval_zero,←coe_evalRingHom,form_map,coe_evalRingHom,
    form_eval _ _ _ _ qn (natDegree_map_le.trans td)] at zm
 exact Multiset.mem_toFinset.mpr ((mem_roots pr).mpr ((mul_eq_zero.mp zm).resolve_left (pow_ne_zero _ qn)))
/- If no trial in this common slope has order at most four, the shifted
   numerator is forced to vanish modulo X^5 at each of the hits. Its second
   coefficient is a unit, so at most two residues remain at the next level. -/
private theorem jetResidues63 {I:Type} {P Q:I → L[X]} {p:I→ℕ} {y:I→E}
  {f:BiPoly L} {T:L[X]}
  (sh:shared53 P Q p) (fd:f.natDegree≤5)
  (fz:((f.comp (C T+X)).coeff 2).eval 0≠0)
  (qn:∀i,p i=1→(Q i).eval 0≠0)
  (matchT:∀i,p i=1→X^2∣T*Q i-P i)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (pay:∀i,p i=1→high 5 (V(y i) f)):
  jetFan63 P Q p:=by
 let F:=f.comp (C T+X)
 let G:=blow (blow F)
 have deg (g:BiPoly L):(blow g).natDegree≤g.natDegree:=by
  change (g.comp (C X*X)).natDegree≤_
  rw[natDegree_comp,natDegree_C_mul X_ne_zero,natDegree_X,mul_one]
 have gd:G.natDegree≤5:=by
  refine (deg _).trans ((deg _).trans ?_)
  unfold F
  rw[natDegree_comp]
  have s:(C T+X:BiPoly L).natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_left _ s).trans (by simpa using fd)
 have cf (i:ℕ):G.coeff i=X^(i+i)*F.coeff i:=by
  unfold G
  rw[blow_coeff,blow_coeff,←mul_assoc,←pow_add]
 have key:¬X^5∣G.coeff 2:=by
  rw[cf,show (5:ℕ)=2+2+1 by decide,pow_add,pow_one,
   mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),X_dvd_iff,coeff_zero_eq_eval_zero]
  exact fz
 have gn:G≠0:=fun e=>key (by rw[e,coeff_zero];exact dvd_zero _)
 obtain ⟨j,U,fac,un⟩:=primitiveFactor gn
 have ud:U.natDegree≤5:=by rw[fac,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at gd;exact gd
 have jl:j<5:=by
  by_contra! bad
  apply key
  rw[fac,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _
 have dec (i:I):∃R:L[X],p i=1→P i=T*Q i+X^2*R:=by
  by_cases ip:p i=1
  case neg=>exact ⟨0,fun h=>False.elim (ip h)⟩
  obtain ⟨R,r⟩:=matchT i ip
  exact ⟨-R,fun _=>by linear_combination -r⟩
 choose R de using dec
 have du:(U.map (evalRingHom 0)).natDegree≤2:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,←X_dvd_iff]
  apply (mul_dvd_mul_iff_left (pow_ne_zero j (X_ne_zero (R:=L)))).mp
  rw[←coeff_C_mul,←fac,←pow_succ,cf]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 refine ⟨sh,(U.map (evalRingHom 0)).roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans du),fun i=>(R i).eval 0/(Q i).eval 0,?_,?_⟩
 ·intro i ip
  have nz:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn i ip;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ nz
  have yv:y i=φ T+φ X*(φ X*v):=by
   apply mul_left_cancel₀ nz
   rw[ye,de i ip,map_add,map_mul,map_mul,map_pow,←ve]
   ring
  apply jetRoot63 un ud fac jl (qn i ip) ve
  have same:V(v) G=V(y i) f:=by
   change eval₂ φ v ((F.comp (C X*X)).comp (C X*X))=_
   unfold F
   simp only[eval₂_comp,eval₂_mul,eval₂_add,eval₂_C,eval₂_X,←yv,coe_eval₂RingHom]
  rw[same]
  exact pay i ip
 intro i k ip kp same
 have d':X∣R i*Q k-Q i*R k:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm ((Q i).eval 0)]
  exact (div_eq_div_iff (qn i ip) (qn k kp)).mp same
 rw[de i ip,de k kp,show (T*Q i+X^2*R i)*Q k-Q i*(T*Q k+X^2*R k)=X^2*(R i*Q k-Q i*R k) by ring,
  show (3:ℕ)=2+1 by decide,pow_succ]
 exact mul_dvd_mul dvd_rfl d'

private theorem jetSample63 {I:Type} [Fintype I] {P Q:I → L[X]} {p a:I→ℕ}
  {h B:BiPoly L} {x:L} {A₄ A₂ A₀:L[X]} {e:ℕ}
  (v:Bench h B e P Q a p x 0)
  (src:h=C A₄*X^4+C A₂*X^2+C A₀) (sh:shared53 P Q p)
  (y:I→E) (ye:∀i,φ (Q i)*y i=φ (P i))
  (small:¬Route54 h 4 P Q p 3 2)
  (hit:∀i,p i=1→(P i).eval 0=x*(Q i).eval 0)
  (qn:∀i,p i=1→(Q i).eval 0≠0)
  (i:I) (hi:p i=1):
  ∃T:L[X],T.eval 0=x∧(∀j,p j=1→X^2∣T*Q j-P j)∧high 5 (V(y i) h):=by
 have nz:=qn i hi
 have cop:IsCoprime (Q i) (X^2):=by
  apply IsCoprime.pow_right
  apply IsCoprime.symm
  exact irreducible_X.coprime_iff_not_dvd.mpr (by rw[X_dvd_iff,coeff_zero_eq_eval_zero];exact nz)
 obtain ⟨T,ap⟩:=approxTag 5 (finiteHit (v.pq i) (hit i hi) (ye i)).1
 have t:X^2∣T*Q i-P i:=by
  apply unpoly
  rw[CharTwo.sub_eq_add,map_add,map_mul,←ye,mul_comm (φ T),←mul_add,add_comm (φ T)]
  exact ((high.basic (Q i)).mul ap).down (by decide)
 have tx:T.eval 0=x:=by
  have b:X∣T*Q i-P i:=(dvd_pow_self _ (by decide:2≠0)).trans t
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,sub_eq_zero,hit i hi] at b
  exact mul_right_cancel₀ nz b
 have close(j:I)(hj:p j=1):X^2∣T*Q j-P j:=by
  apply cop.symm.dvd_of_dvd_mul_left
  rw[show Q i*(T*Q j-P j)=(T*Q i-P i)*Q j+(P i*Q j-Q i*P j) by ring]
  exact dvd_add (dvd_mul_of_dvd_left t _) (sh i j hi hj)
 refine ⟨T,tx,close,?_⟩
 have a5:X^5∣h.eval T:=by
  by_contra no
  have nn:h.eval T≠0:=by intro hz;exact no (hz ▸ dvd_zero _)
  have hc:(h.eval T).rootMultiplicity 0≤4:=by
   by_contra! k
   apply no
   simpa using (le_rootMultiplicity_iff (a:=(0:L)) nn).mp (show 5≤(h.eval T).rootMultiplicity 0 by omega)
  apply small
  refine .inr ⟨by norm_num,fun _ _=>⟨T,by rwa [form_one _ _ _ v.hd.le],?_,close⟩⟩
  rw[form_one _ _ _ v.hd.le]
  norm_num
  exact_mod_cast hc
 rw[add_comm] at ap
 exact valSum src 5 ap (by rw[scalarVal src];exact hpoly a5)

include N in
theorem jetAlternatives63 {I:Type} [Fintype I] {P Q:I → L[X]} {p a:I→ℕ}
  {h f B:BiPoly L} {x:L} {A₄ A₂ A₀:L[X]} {e:ℕ}
  (v:Bench h B e P Q a p x 0)
  (src:h=C A₄*X^4+C A₂*X^2+C A₀)
  (ex:¬OrdinaryOrder (f.comp (C (C x)+X)) 3∨¬OrdinaryOrder (h.comp (C (C x)+X)) 3)
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fd:f.natDegree≤5) (sh:shared53 P Q p) (bb:X∣A₂) (cc:X^3∣h.eval (C x))
  (y:I→E) (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i)):
  Route54 h 4 P Q p 3 2 ∨ (jetFan63 P Q p ∧ ∀i,3*p i≤capW a p 0 0 i):=by
 by_cases small:Route54 h 4 P Q p 3 2
 ·exact .inl small
 right
 have hit(i:I)(hi:p i=1):(P i).eval 0=x*(Q i).eval 0:=by
  by_contra ne
  simp[v.hit,ne] at hi
 have qn(i:I)(hi:p i=1):(Q i).eval 0≠0:=by
  rcases v.pq i with o|o
  ·exact right_ne_zero_of_mul (hit i hi ▸ o)
  exact o
 have sampleT:=jetSample63 v src sh y ye small hit qn
 have pay(i:I)(hi:p i=1):high 5 (V(y i) f):=by
  obtain ⟨_,_,_,hh⟩:=sampleT i hi
  have yr:high 0 (y i):=(finiteHit (y:=y i) (P:=P i) (Q:=Q i) (c:=x) (v.pq i) (hit i hi) (ye i)).1
  rw[slo i]
  apply high.mul (i:=5) (j:=0)
  ·exact hh
  exact (regular12 N yr).1
 have existsHit:∃i,p i=1:=by
  by_contra none
  exact small (.inr ⟨by norm_num,fun i hi=>False.elim (none ⟨i,hi⟩)⟩)
 obtain ⟨i,hi⟩:=existsHit
 obtain ⟨T,tx,close,_⟩:=sampleT i hi
 have ho:=base53 x src bb cc
 let F:=f.comp (C (C x)+X)
 have fc:X^2∣F.coeff 1:=by
  unfold F
  rw[fe,X_pow_dvd_iff]
  intro k hk
  rw[coeff_derivative,ho (k+1) 0 (by omega),zero_mul]
 have yi:high 1 (y i+φ (C x)):=(finiteHit (v.pq i) (hit i hi) (ye i)).2
 have paid:high 3 (V(y i) f):=(pay i hi).down (by decide)
 have li:=deduct53 (g:=f) (y:=y i) (x:=x) yi fc paid
 have nz:=lead53 F _ yi li fc (ex.resolve_right (fun h'=>h' ho))
 have fz:((f.comp (C T+X)).coeff 2).eval 0≠0:=by
  have eq:(f.comp (C T+X)).map (evalRingHom 0)=F.map (evalRingHom 0):=by
   unfold F
   simp only[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,coe_evalRingHom,tx,eval_C]
  have ce:=congrArg (fun R:L[X]=>R.coeff 2) eq
  rw[coeff_map,coeff_map,coe_evalRingHom] at ce
  rwa[ce]
 refine ⟨jetResidues63 sh fd fz qn close ye pay,?_⟩
 intro j
 by_cases h1:p j=1
 ·obtain ⟨_,_,_,hh⟩:=sampleT j h1
  have a5:5≤a j:=by
   rw[v.eq j]
   apply (le_rootMultiplicity_iff (a:=(0:L)) (v.fn j)).mpr
   simpa using formPay (v.qn j) (ye j) v.hd.le hh
  unfold capW capV
  omega
 have zero:p j=0:=by
  rw[v.hit]
  split
  ·rename_i eq
   exact False.elim (h1 (by rw[v.hit,if_pos eq]))
  rfl
 rw[zero,mul_zero]
 exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
