import ProximityPrize.SubmissionLower.DiscCenter18
import ProximityPrize.SubmissionLower.MoveProof18
import ProximityPrize.SubmissionLower.DiscUniform18
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Disc18
open Scalar7109.Discs Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{P Q:Biv k}
 {D d a b n c u t v w z:ℕ}{ι:Type} [Fintype ι]{pin msg:ι→k}
def TightRate(D d a b w c u t v z:ℕ):Prop:=
 0<z∧u*(2*d-2)+t*d≤z*w ∧
 u*(D*d*(d-1))+t*(d*D)+262144*v≤z*(c*d) ∧
 ∀x∈range (d+1), ∀y∈range (d+1),x≤y→y≤2*x →
  z*(a*x+b*y)≤u*(x*(x-1)+(y-x)^2)+t*(if y=d then x else 0)+v
instance (D d a b w c u t v z:ℕ):Decidable (TightRate D d a b w c u t v z):=by
 unfold TightRate
 infer_instance
variable(K:Type)[Field K][Algebra (Polynomial k) K][IsFractionRing (Polynomial k) K]
 [CharP K 2130706433]
include K in
theorem tight_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (hp:Irreducible P)(hd':2≤P.natDegree)(hu:P.natDegree<2130706433)
  (hr:TightRate D P.natDegree a b w c u t v z)(msg:ι→k):
  dues pin msg a b P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 have hd:0<P.natDegree:=by omega
 let d:=P.natDegree
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le (height_floor hp.ne_zero D)
 have hh:(∑i,energy (pin i) (msg i) P)≤D*d*(d-1)+(2*d-2)*e:=by
  refine(sum_le_sum ?_).trans (Triad18.disc_bound K hi hp hd hu he msg)
  intro i _
  exact Nat.le_add_right _ _
 obtain⟨hz,h₁,h₂,h₃⟩:=hr
 have cell (i:ι):
   z*(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P) ≤
   u*energy (pin i) (msg i) P+t*centerLoad (pin i) (msg i) P+v:=by
  have hs:=level_shape hp.ne_zero (pin i) (msg i)
  have hy:=level_cap hp hd (pin i) (msg i)
  exact h₃ _ (mem_range.mpr (by omega)) _ (mem_range.mpr (by omega)) hs.1 hs.2
 have budget:=sum_le_sum (s:=univ) (fun i _=>cell i)
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_const,card_univ,hc,smul_eq_mul] at budget
 have hl:dues pin msg a b P≤w*e+c*d:=by
  apply le_of_mul_le_mul_left _ hz
  have hv:=Nat.mul_le_mul_left u hh
  rw[mul_add,←mul_assoc u (2*d-2)] at hv
  have hh':=Nat.mul_le_mul_left t (center_bound K hi hp hd' hu he msg)
  rw[mul_add,mul_add,←mul_assoc t P.natDegree e] at hh'
  have hc':=Nat.mul_le_mul_right e h₁
  rw[add_mul] at hc'
  rw[mul_add,←mul_assoc z w]
  unfold dues d at *
  omega
 rw[he,mul_add]
 unfold d at hl
 omega
structure TightProfile(D n a b w c:ℕ):Prop where
 char:n<2130706433
 constant:a+2*b≤w
 rate:∀d,2≤d→d≤n→ ∃u t v z,TightRate D d a b w c u t v z
include K in
theorem tight_aggregate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:TightProfile D n a b w c)(hp:P≠0)(hdeg:P.natDegree≤n)
  (hl:LineCap pin msg D a b w c P):
  dues pin msg a b P+w*(D*P.natDegree)≤w*height D P+c*P.natDegree:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit G hu=>
  rw[natDegree_eq_zero_of_isUnit hu,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
  exact dues_scalar hi hp (natDegree_eq_zero_of_isUnit hu) h.constant D msg
 | mul P G hP hG ih=>
  rw[natDegree_mul hG.ne_zero hP] at hdeg ⊢
  have hgp:dues pin msg a b G+w*(D*G.natDegree)≤w*height D G+c*G.natDegree:=by
   by_cases h₀:G.natDegree=0
   · rw[h₀,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
     exact dues_scalar hi hG.ne_zero h₀ h.constant D msg
   by_cases h₁:G.natDegree=1
   · rw[h₁,mul_one,mul_one]
     exact hl G (dvd_mul_right ..) hG h₁
   obtain⟨u,t,v,z,hr⟩:=h.rate G.natDegree (by omega) (by omega)
   exact tight_rate K hi hc hG (by omega) (lt_of_le_of_lt (by omega) h.char) hr msg
  have ht:=ih hP (by omega) (fun Q hq=>hl Q (dvd_mul_of_dvd_right hq _))
  have hh:=Nat.mul_le_mul_left w (height_mul hG.ne_zero hP D)
  rw[mul_add] at hh
  rw[mul_add D,mul_add w,mul_add c]
  have:=dues_mul hG.ne_zero hP pin msg a b
  omega
open Aster71.Contact Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
variable{ν:Shape}{H:Form k}{μ:ι→ℕ}
include K in
theorem tight_total_rate(hi:Function.Injective pin)(hc:Fintype.card ι=262144)
  (h:TightProfile D n a b w c)(hf:fiber H ν≠0)(hd:H.totalDegree≤n+ν.degree)
  (hl:LineCap pin msg D a b w c (fiber H ν))(hbc:w*D≤c)
  (hr:LocalLaw pin msg μ H ν u):
  (a+b)*(∑i,μ i)+b*((u+2)/3)*262144+w*(D*H.totalDegree)
   ≤ w*Raw.altitude D H+(a+b)*ν.degree*262144+c*(H.totalDegree-ν.degree):=by
 let P:=fiber H ν
 have hs (i:ι):(a+b)*μ i+b*((u+2)/3) ≤
   (a+b)*ν.degree+(a*level (pin i) (msg i) 1 P+b*level (pin i) (msg i) 2 P):=by
  have h₁:=Nat.mul_le_mul_left a (hr i).1
  have h₂:=Nat.mul_le_mul_left b (hr i).2
  rw[mul_add] at h₁
  rw[mul_add,mul_add] at h₂
  rw[add_mul,add_mul]
  unfold P
  omega
 have hj:=sum_le_sum (s:=univ) fun i _=>hs i
 rw[sum_add_distrib,sum_const,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,
   smul_eq_mul,←mul_sum,mul_comm 262144,mul_comm 262144] at hj
 have hdeg:=fiber_degree hf
 have hag:=tight_aggregate K hi hc h hf (by omega) hl
 obtain⟨e,he⟩:=Nat.exists_eq_add_of_le hdeg
 have hfib:=Nat.mul_le_mul_left w (fiber_height hf D)
 rw[mul_add] at hfib
 have hb:=Nat.mul_le_mul_right e hbc
 have htot:H.totalDegree-ν.degree=(fiber H ν).natDegree+e:=by omega
 have hmul:w*(D*H.totalDegree)=w*(D*(fiber H ν).natDegree)+w*(D*ν.degree)+w*D*e:=by
  rw[he];ring
 rw[htot,hmul,mul_add c]
 unfold dues at hag
 unfold P at hj
 omega
end Aster71.Disc18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.MarkMove18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
open Contact Contact.DiscDone18 Contact.DiscMark18 Disc18
open Scalar7109.Discs
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {fam:Family}{ρ:K →+* k}{R H:Form k}{ν:Shape}{μ:I→ℕ}
 {b N i j L h n t u s r:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
theorem pole_gap(H:Form k)(hh:h≤1074):
  altitude 132145 H+h*H.totalDegree≤altitude (131071+h) H+1074*H.totalDegree:=by
 have hd:altitude 132145 H≤altitude (131071+h) H+(1074-h)*H.totalDegree:=by
  refine altitude_iff.mpr fun x hx=> ?_
  have h₀:=Nat.add_le_add (Raw.ceiling (131071+h) H x hx)
   (Nat.mul_le_mul_left (1074-h) (show x.degree≤H.totalDegree from MvPolynomial.le_totalDegree hx))
  rw[add_assoc,←add_mul,show 131071+h+(1074-h)=132145 by omega] at h₀
  exact h₀
 have hc:=Nat.add_le_add_right hd (h*H.totalDegree)
 rw[add_assoc,←add_mul,Nat.sub_add_cancel hh] at hc
 exact hc
structure MarkRate where
 a:ℕ
 b:ℕ
 w:ℕ
 c:ℕ
variable{v v':MarkRate}
def MarkRate.Valid(b t u:ℕ)(v:MarkRate):Prop:=
 v.a+v.b=10000∧v.w*132145≤v.c ∧
 (u=0→(2*v.a+v.b)*262144≤2*v.c)∧TightProfile 132145 (b-t) v.a v.b v.w v.c
def MarkRate.rule(b t u c w:ℕ)(v:MarkRate):Rule:=
 ⟨10000,v.b*((max 6 u+2)/3)*262144+v.w*(132145*b),v.w,10000*t*262144+v.c*(b-t),c,w⟩
def MarkRate.Cap(ρ:K →+* k)(fam:Family)(P:Scalar7109.Discs.Biv k)(v:MarkRate):Prop:=
 LineCap (grid ρ) (word ρ fam) 132145 v.a v.b v.w v.c P
def MarkRate.Price(b t u L h s:ℕ)(v:MarkRate):=
 10000*s+(v.b*((max 6 u+2)/3)*262144+v.w*(132145*b)+v.w*(h*b)) ≤
  (10000*t*262144+v.c*(b-t))+v.w*(L+1074*b)
include E in
theorem pressure(hu:6≤u)(hf:fiber H ν≠0)(hh:h≤1074)
  (hv:LocalLaw (grid ρ) (word ρ fam) μ H ν u)
  (hr:v.Valid H.totalDegree ν.degree u)
  (hc:v.Cap ρ fam (fiber H ν)):
  v.Price H.totalDegree ν.degree u (altitude (131071+h) H) h (∑i,μ i):=by
 have hd:=fiber_degree hf
 have hs:=tight_total_rate E (grid_inj ρ) IRSProfile.card_index hr.2.2.2 hf
  (by omega) hc hr.2.1 hv
 have hg:=Nat.mul_le_mul_left v.w (pole_gap H hh)
 rw[mul_add,mul_add] at hg
 rw[hr.1] at hs
 rw[←max_eq_right hu] at hs
 change 10000*(∑i,μ i)+v.b*((max 6 u+2)/3)*262144+v.w*(132145*H.totalDegree) ≤
  v.w*altitude 132145 H+10000*ν.degree*262144+v.c*(H.totalDegree-ν.degree) at hs
 unfold MarkRate.Price
 rw[mul_add v.w]
 omega
def Supply(ρ:K →+* k)(fam:Family)(b N L h s:ℕ):=
 ∃(r n:ℕ) (χ:I→ℕ),(∀i,χ i≤r)∧Mark ρ fam χ n∧Plans b 6 N L h n s (∑i,χ i) r
def Start(b N i j t u:ℕ)(v:MarkRate):=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:Scalar7109.Discs.Biv k)(L h s:ℕ),Contact.Fits fam 132145 →
  953≤h→h≤1074→i≤L→ L≤j→(131071+h)*b≤L →
  (∀x:MarkRate,x.Valid b t u→x.Cap ρ fam P→x.Price b t u L h s) →
  v.Cap ρ fam P→ Supply ρ fam b N L h s
theorem start(hv:v.Valid b t u)
  (hs:FullScope b 6 N 0 i j 0 0 (v.rule b t u 0 0)):Start b N i j t u v:=by
 intro k _ _ ρ fam P L h s _ hf hh hi hj hd hq hc
 exact⟨0,0,fun _=>0,fun _=>le_rfl,unmarked ρ fam,
  hs _ _ _ _ _ hf hh hi hj le_rfl le_rfl hd ⟨hq v hv hc,by simp[MarkRate.rule]⟩⟩
theorem Start.step(hprev:Start b N i j t u v)(hden:v.a+v.b=10000)
  (hb:10000*262144+v.w*132145≤v.c+v.w*(n+1))
  (hv:v'.Valid b t u)
  (hs:FullScope b 6 N 1 i j 132145 n (v'.rule b t u v.c v.w)):
  Start b N i j t u v':=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq hc
 by_cases hcap:v.Cap ρ fam P
 · exact hprev k ρ fam P L h s fit hf hh hi hj hd hq hcap
 obtain⟨Q,hQ,hg,hr⟩:=marked_fail hcap
 rw[hden] at hr
 have ho:132145≤height 132145 Q:=by
  simpa only[hg,mul_one] using height_floor hQ.ne_zero 132145
 have hu:=agree_total_le IRSProfile.card_index hQ hg (grid ρ) (word ρ fam)
 have hn:height 132145 Q≤n:=by
  by_contra! h
  have hy:=Nat.mul_le_mul_left v.w (show n+1≤height 132145 Q from h)
  omega
 exact⟨1,_,_,agree_le hQ hg _ _,linear_mark hQ hg fit ρ,
  hs _ _ _ _ _ hf hh hi hj ho hn hd ⟨hq v' hv hc,(Nat.add_comm ..).le.trans hr.le⟩⟩
def Done(b N i j t u:ℕ):=
 ∀(k:Type) [Field k] [CharP k 2130706433] (ρ:K →+* k) (fam:Family)
  (P:Scalar7109.Discs.Biv k)(L h s:ℕ),Contact.Fits fam 132145 →
  953≤h→h≤1074→i≤L→ L≤j→(131071+h)*b≤L →
  (∀x:MarkRate,x.Valid b t u→x.Cap ρ fam P→x.Price b t u L h s) →
  Supply ρ fam b N L h s
theorem Start.done(hprev:Start b N i j t u v)
  (hw:v.a+v.b≤v.w)(hc:(v.a+v.b)*215994≤v.c):Done b N i j t u:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 exact hprev k ρ fam P L h s fit hf hh hi hj hd hq
  ((fits_data ρ fit).lineCap (grid_inj ρ) IRSProfile.card_index hw hc P)
theorem Done.join(h₁:Done b N i n t u)(h₂:Done b N (n+1) j t u):Done b N i j t u:=by
 intro k _ _ ρ fam P L h s fit hf hh hi hj hd hq
 by_cases hx:L≤n
 · exact h₁ k ρ fam P L h s fit hf hh hi hx hd hq
 exact h₂ k ρ fam P L h s fit hf hh (by omega) hj hd hq
include E in
theorem broad_pressure(hf:fiber H ν≠0)(hh:h≤1074)
  (hv:LocalLaw (grid ρ) (word ρ fam) μ H ν u)(ht:SixCase ν.degree u)
  (hr:v.Valid H.totalDegree 2 0)
  (hc:v.Cap ρ fam (fiber H ν)):
  v.Price H.totalDegree 2 0 (altitude (131071+h) H) h (∑i,μ i):=by
 have hd:=fiber_degree hf
 have he:=six_delta (by omega:ν.degree≤H.totalDegree) ht (hr.2.2.1 rfl)
 have hs:=tight_total_rate E (grid_inj ρ) IRSProfile.card_index hr.2.2.2 hf
  (by unfold SixCase at ht;omega) hc hr.2.1 hv
 have hg:=Nat.mul_le_mul_left v.w (pole_gap H hh)
 rw[mul_add,mul_add] at hg
 rw[hr.1] at hs he
 change 10000*(∑i,μ i)+v.b*((u+2)/3)*262144+v.w*(132145*H.totalDegree) ≤
  v.w*altitude 132145 H+10000*ν.degree*262144+v.c*(H.totalDegree-ν.degree) at hs
 unfold MarkRate.Price
 rw[mul_add v.w,show((max 6 0+2)/3)=2 by decide]
 omega
end Aster71.Swell.MarkMove18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.MarkMove18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
open Contact Contact.DiscDone18 Contact.DiscMark18 Disc18
open Scalar7109.Discs
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Infinite E][CharP k 2130706433][CharP E 2130706433]
 {fam:Family}{ρ:K →+* k}{R H:Form k}{ν:Shape}{μ:I→ℕ}
 {b N i j L h n t u s r:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Deck Koala73.Slices Koala73.Slices.Orbit
variable{q:ℕ}
def Coverage(b N i j:ℕ):Prop:=
 Done b N i j 2 0∨ ∀t u,SixCase t u→Done b N i j t u
theorem broad_bound
  (hl:Reach18.High b 6 (unit18*q) j)
  (hbl:8≤b)(hbh:b≤39)
  (hcover:Coverage b (unit18*q) (132024*b) j):Bound18 b 6 q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 subst b
 obtain⟨_,_,_,_,_,c,h₁,h₂⟩:=p.chord
 obtain⟨D,S,hτ⟩:=nau9 ρ c h₁ h₂
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) r.full.prime
 have hx:=p.widebox r.toAtom
 obtain⟨δ₀,hd⟩:=has_shift hφ hf g.d
 rw[←hi] at hl
 have h₃:=hl.low r g hx hτ
 have h₄:=altitude_degree (131071+D.natDegree) r.prime.ne_zero
 have h₅:=(Nat.mul_le_mul_right H.totalDegree
  (show 132024≤131071+D.natDegree by have:=hτ.floor;omega)).trans h₄
 choose μ hμ using fun i=>precision_exists r.toAtom (grid ρ i) (word ρ fam i)
 obtain⟨ν,u,hbase,ht,hμ'⟩:=peak_six r.prime.ne_zero hi hμ
 have hpay:Supply ρ fam H.totalDegree (unit18*q) (altitude (131071+D.natDegree) H)
   D.natDegree (∑i,μ i):=by
  rcases hcover with hall|heach
  · exact hall k ρ fam (fiber H ν) _ _ _ p.fits hτ.floor hτ.tight h₅ h₃ h₄
     (fun _ hw hz=>broad_pressure (E:=E) hbase hτ.tight hμ' ht hw hz)
  exact heach _ _ ht k ρ fam (fiber H ν) _ _ _ p.fits hτ.floor hτ.tight h₅ h₃ h₄
   (fun _ hw hz=>pressure (E:=E) (by unfold SixCase at ht;omega) hbase hτ.tight hμ' hw hz)
 obtain⟨r₀,n,χ,hχ,hm,hterms⟩:=hpay
 rw[←hi] at hterms
 exact plans_forbid hτ r g hφ hf hd hbl hbh (by omega) (by omega) hμ hχ hm hterms hl.bound h₃
end Aster71.Swell.MarkMove18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
namespace Aster71.Swell.MarkMove18
private theorem no7e:Reach18.High 11 6 54600000000000000 2434571:=by
 refine⟨by decide,by decide+kernel,[⟨6145,3737,6227,120,2439365,86336863963705⟩,⟨4462,2711,4523,87,2448102,23982482092474⟩,⟨5280,3249,5305,99,2470915,48477413888471⟩,⟨4376,2708,4415,82,2527173,23374963118308⟩,⟨5262,3356,5396,101,2589528,53310204101679⟩,⟨1536,984,1568,28,2769457,397704164959⟩,⟨4829,3258,5081,89,3031015,46483615283920⟩],?_⟩
 decide+kernel
private def rb11r0:MarkRate:=⟨5450,4550,14750,2102000000⟩
private theorem no6g:(rb11r0).Valid 11 2 0:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro d hd hn
 change d≤9 at hn
 interval_cases d
 · exact⟨5000,0,10000,1,by decide+kernel⟩
 · exact⟨1270,1640,17460,1,by decide+kernel⟩
 · exact⟨16350,8200,171900,9,by decide+kernel⟩
 · exact⟨5000,0,68650,3,by decide+kernel⟩
 · exact⟨15850,625,284000,11,by decide+kernel⟩
 · exact⟨7375,0,177600,6,by decide+kernel⟩
 · exact⟨1000,0,35100,1,by decide+kernel⟩
 · exact⟨910,0,38160,1,by decide+kernel⟩
private theorem no6y:Info 0 11 6 54600000000000000 54600000000000000 54569165972 ⟨6,10,4,1,1,88101⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,138,2325082,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem nm7g:Scope 0 11 6 54600000000000000 0 1452264 2434571 0 0 ⟨10000,23826036650,14750,24160880000,0,0⟩:=
 no6y.paid ⟨⟨720000,306460,3643658,545515,1025,0,⟨3633395387227610111656,290496585593397156476,0⟩⟩,⟨5996922834178787498374998,349327795,[(61292,88556670),(122584,152795158),(183876,218092871),(245168,283657292)]⟩⟩ Kq
theorem nBN6:Scope 0 11 6 54600000000000000 0 1452264 2434571 0 0 ⟨10000,23826036650,14750,24160880000,0,0⟩:=
 nm7g
private theorem nem5:Info 2 11 6 54600000000000000 54600000000000000 54569165972 ⟨6,20,7,2,2,88113⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,157,2657237,114800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem nm7h:Scope 2 11 6 54600000000000000 0 1452264 1944083 0 0 ⟨10000,23826036650,14750,24160880000,0,0⟩:=
 nem5.paid ⟨⟨471224,188263,1715095,364155,1589,0,⟨651986143151601946177,39257733961389732499,0⟩⟩,⟨728777577508882237700414,129427680,[(62755,67949524),(125509,97351809)]⟩⟩ Kq
private theorem nm7i:Scope 2 11 6 54600000000000000 0 1944084 2434571 0 0 ⟨10000,23826036650,14750,24160880000,0,0⟩:=
 nem5.paid ⟨⟨471224,212691,1715095,362157,1131,0,⟨774448449239323420561,57937402726211187348,0⟩⟩,⟨1218886993146229192951495,159208108,[(70897,93677642),(141795,124238717)]⟩⟩ Kq
theorem nBN7:Scope 2 11 6 54600000000000000 0 1452264 2434571 0 0 ⟨10000,23826036650,14750,24160880000,0,0⟩:=
 (Scope.joinL nm7h nm7i)
private theorem no6z:Info 3 11 6 54600000000000000 54593872102739319 54563038075 ⟨6,18,4,1,2,88174⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,248,4185148,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem nm7j:Scope 3 11 6 54600000000000000 0 1452264 2434571 0 0 ⟨10000,23826036650,14750,24160880000,0,0⟩:=
 no6z.paid ⟨⟨465000,194242,2276812,354089,880,0,⟨626473129447639959515,46654412798369725683,0⟩⟩,⟨1022815725706421304385852,238637236,[(24280,67371035),(48560,87793896),(72840,111482628),(97121,136291268),(121401,161589331),(145681,187141828),(169961,212842314)]⟩⟩ Kq
theorem nBN8:Scope 3 11 6 54600000000000000 0 1452264 2434571 0 0 ⟨10000,23826036650,14750,24160880000,0,0⟩:=
 nm7j
private theorem nA4m:FullScope 11 6 54600000000000000 0 1452264 2434571 0 0 ⟨10000,23826036650,14750,24160880000,0,0⟩:=
 full_scope nBN6 (by omega) nBN7 nBN8
private theorem nmI2:Start 11 54600000000000000 1452264 2434571 2 0 (rb11r0):=
 start no6g nA4m
private def rb11r1:MarkRate:=⟨4517,5483,15483,2159940000⟩
private theorem no6h:(rb11r1).Valid 11 2 0:=by
 refine⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro d hd hn
 change d≤9 at hn
 interval_cases d
 · exact⟨4517,0,10966,1,by decide+kernel⟩
 · exact⟨3551,11932,92898,5,by decide+kernel⟩
 · exact⟨13551,11932,188694,9,by decide+kernel⟩
 · exact⟨4034,1449,78211,3,by decide+kernel⟩
 · exact⟨29034,8381,623184,22,by decide+kernel⟩
 · exact⟨1250,0,30966,1,by decide+kernel⟩
 · exact⟨8551,2415,404436,10,by decide+kernel⟩
 · exact⟨15483,0,619347,16,by decide+kernel⟩
private theorem nc2K:Info 0 11 6 54600000000000000 54600000000000000 54569165972 ⟨6,10,4,1,1,88101⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,138,2325082,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem nm7k:Scope 0 11 6 54600000000000000 1 1452264 1944083 132145 167361 ⟨10000,25380682489,15483,24682340000,2102000000,14750⟩:=
 nc2K.paid ⟨⟨413788,177861,3292465,461061,7300,11,⟨1118908690318190552417,2677105969681070215,416733455871966882488⟩⟩,⟨723565100214786113040053,193602999,[(59287,71092182),(118574,131192918)]⟩⟩ Kq
private theorem nm7l:Scope 0 11 6 54600000000000000 1 1944084 2189327 132145 167361 ⟨10000,25380682489,15483,24682340000,2102000000,14750⟩:=
 nc2K.paid ⟨⟨389713,180242,3249545,454548,7350,11,⟨1129638461588278890911,241338373346976014,421411169261237615451⟩⟩,⟨710430887068766148079210,196070073,[(60080,71698928),(120161,132764317)]⟩⟩ Kq
private theorem nm7m:Scope 0 11 6 54600000000000000 1 2189328 2434571 132145 167361 ⟨10000,25380682489,15483,24682340000,2102000000,14750⟩:=
 nc2K.paid ⟨⟨395000,199716,3249545,473491,7554,11,⟨1516016063813130197507,187377909739070918,556671205501980112585⟩⟩,⟨979441000069679286113494,216922421,[(66572,78523486),(133144,146617363)]⟩⟩ Kq
theorem nBN9:Scope 0 11 6 54600000000000000 1 1452264 2434571 132145 167361 ⟨10000,25380682489,15483,24682340000,2102000000,14750⟩:=
 (Scope.joinL nm7k (Scope.joinL nm7l nm7m))
private theorem nc2L:Info 2 11 6 54600000000000000 54600000000000000 54569165972 ⟨6,20,7,2,2,88113⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,157,2657237,114800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem nm7n:Scope 2 11 6 54600000000000000 1 1452264 1944083 132145 167361 ⟨10000,25380682489,15483,24682340000,2102000000,14750⟩:=
 nc2L.paid ⟨⟨408323,177861,1934066,444334,7015,10,⟨1029655300368277011705,3719910546980017312,355538951443889661629⟩⟩,⟨455289704990567379571872,105309367,[(59287,54976071),(118575,77682651)]⟩⟩ Kq
private theorem nm7o:Scope 2 11 6 54600000000000000 1 1944084 2434571 132145 149753 ⟨10000,25380682489,15483,24682340000,2102000000,14750⟩:=
 nc2L.paid ⟨⟨511000,230209,2104494,619348,8909,16,⟨3513537142578698674549,5674434423286406593,1635459147480281248799⟩⟩,⟨1191506064509680011919083,134251319,[(76737,67030265),(153473,97717831)]⟩⟩ Kq
private theorem nm7p:Scope 2 11 6 54600000000000000 1 1944084 2434571 149754 167361 ⟨10000,25380682489,15483,24682340000,2102000000,14750⟩:=
 nc2L.paid ⟨⟨489805,230393,1962523,774457,9428,32,⟨5466127924080202436632,0,3620757350516432447270⟩⟩,⟨1129006817054614971051686,133541546,[(76797,65388045),(153595,96659956)]⟩⟩ Kq
theorem nBO0:Scope 2 11 6 54600000000000000 1 1452264 2434571 132145 167361 ⟨10000,25380682489,15483,24682340000,2102000000,14750⟩:=
 (Scope.joinL nm7n (Scope.joinN nm7o nm7p))
private theorem nc2M:Info 3 11 6 54600000000000000 54593872102739319 54563038075 ⟨6,18,4,1,2,88174⟩:=by
 refine⟨?_,?_,?_,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,248,4185148,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private theorem nm7q:Scope 3 11 6 54600000000000000 1 1452264 1944083 132145 167361 ⟨10000,25380682489,15483,24682340000,2102000000,14750⟩:=
 nc2M.paid ⟨⟨413788,177861,2493514,461061,7300,11,⟨1118908690318190552417,2677105969681070215,416733455871966882488⟩⟩,⟨685691397254567063565430,194430356,[(59287,72308203),(118574,131848738)]⟩⟩ Kq
private theorem nm7r:Scope 3 11 6 54600000000000000 1 1944084 2189327 132145 167361 ⟨10000,25380682489,15483,24682340000,2102000000,14750⟩:=
 nc2M.paid ⟨⟨395000,181606,2395998,460676,7448,11,⟨1179453125320802819162,120994107602064363,439526272608577821122⟩⟩,⟨693302701018534892309945,198275431,[(60535,73230668),(121070,134299806)]⟩⟩ Kq
private theorem nm7s:Scope 3 11 6 54600000000000000 1 2189328 2434571 132145 167361 ⟨10000,25380682489,15483,24682340000,2102000000,14750⟩:=
 nc2M.paid ⟨⟨389713,199716,2317817,460184,7454,10,⟨1430008804506971426785,0,490610728994510782404⟩⟩,⟨901464840572651725334867,217857956,[(66572,79339975),(133144,147052224)]⟩⟩ Kq
theorem nBO1:Scope 3 11 6 54600000000000000 1 1452264 2434571 132145 167361 ⟨10000,25380682489,15483,24682340000,2102000000,14750⟩:=
 (Scope.joinL nm7q (Scope.joinL nm7r nm7s))
private theorem nA4n:FullScope 11 6 54600000000000000 1 1452264 2434571 132145 167361 ⟨10000,25380682489,15483,24682340000,2102000000,14750⟩:=
 full_scope nBN9 (by omega) nBO0 nBO1
private theorem nmI3:Start 11 54600000000000000 1452264 2434571 2 0 (rb11r1):=
 nmI2.step (by decide) (n:=167361) (by decide) no6h nA4n
theorem nqP8:Done 11 54600000000000000 1452264 2434571 2 0:=
 nmI3.done (by decide) (by decide)
theorem nc7z:Contact.Bound18 11 6 54600:=
 broad_bound no7e (by decide) (by decide) (Or.inl nqP8)
end Aster71.Swell.MarkMove18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Aster71.Swell.Bay18
open Contact
def prices:List (ℕ×ℕ×ℕ):=[(11,6,54600)]
theorem settled:Settled18 prices:=
 naa1 MarkMove18.nc7z (nae2)
end Aster71.Swell.Bay18
end
