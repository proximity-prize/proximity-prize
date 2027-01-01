import ProximityPrize.SubmissionLower.HingeCrest
import ProximityPrize.SubmissionLower.CroppedInterpolation
import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.DoubleRowThree
import ProximityPrize.SubmissionLower.FacetCurve
import ProximityPrize.SubmissionLower.DoubleMomentPoles
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Swell
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset Clipped Biv Banner Contact
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w z:ℕ}
variable{L δ i' h' k':ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
theorem row_bump(x:Shape)(n:ℕ):
  Banner.tail (Trim.add3 n x)=Banner.tail x+3*n:=by
 rw[tail_eq,tail_eq,Trim.slot3]
 simp only[Trim.add3,Finsupp.add_apply,Finsupp.single_apply]
 norm_num
 omega
theorem row_size(h:Clipped.Fits a w z)(q t:ℕ):
  (Banner.row a w q t).card=(rowC a w z q t).card +
   (Banner.row (a-(z+1)) (w-3*(z+1)) (q+3*(z+1)) t).card:=by
 have hs:=Trim.entries_split (w:=w) (n:=w-3*(z+1)) (by have:=h.deep;omega)
  h.first (fun x=>if Banner.tail x+q=t then (1:ℕ) else 0)
 have he (x:Shape):Banner.tail (Trim.add3 (z+1) x)+q=Banner.tail x+(q+3*(z+1)):=by
  rw[row_bump];omega
 simp only[he,Nat.sub_sub] at hs
 simpa[Banner.row,rowC,Nat.sub_sub] using hs
def volumeC(a w z q t:ℕ):=
 (if q≤t then vol a w (t-q) else 0) -
  (if q+3*(z+1)≤t then vol (a-(z+1)) (w-3*(z+1)) (t-(q+3*(z+1))) else 0)
theorem vol_eqC(h:Clipped.Fits a w z)(q t:ℕ):
  (rowC a w z q t).card=volumeC a w z q t:=by
 rw[volumeC,←volume h.tall,←volume h.small,←slices,←slices,row_size h,Nat.add_sub_cancel]
def countC(a w z b u q t:ℕ):=
 volumeC a w z 0 t-volumeC (a-b) (w-u) (z-2) q t
def totalC(a w z b u q i x:ℕ)(xs:List Node):=
 Contact.loop (fun t=>countC a w z b u q t*bdr u q i x xs t) (w+1)
theorem totalC_eq(ha:Clipped.Fits a w z)(ht:Clipped.Fits (a-b) (w-u) (z-2))(q i x:ℕ)(xs:List Node):
  ∑t∈range (w+1),incrementC a w z b u q t*bdr u q i x xs t =
   totalC a w z b u q i x xs:=by
 rw[totalC,Contact.loop_eq]
 simp_rw [incrementC,countC,vol_eqC ha,vol_eqC ht]
def fitsTest(a w z:ℕ):=
 decide (w≤a∧3*(z+1)≤w∧poleFast (a-(z+1)) (w-3*(z+1))≤poleFast a w)
theorem fits_sound(h:fitsTest a w z=true):Clipped.Fits a w z:=by
 rw[fitsTest,decide_eq_true_eq] at h
 exact⟨h.1,h.2.1,h.2.2⟩
structure PageC(b u a w z l e c:ℕ):Prop where
 floor:floorCash u≤cash b u
 small:b*a<2130706433
 labels:a≤l
 bound:l<18000000
 positive:0<e
 large:Clipped.Fits a w z
 residual:Clipped.Fits (a-b) (w-u) (z-2)
 supply:∃r:ℕ→ℕ,
  (∑t∈range (w+1),incrementC a w z b u u t*r t)≤c ∧
   ∀t≤w,Suitable b u a w l e u t (r t)
theorem pageC{x:ℕ}{xs:List Node}
  (h:pageTest b u a w l e i x xs=true)
  (hf₁:fitsTest a w z=true)(hf₂:fitsTest (a-b) (w-u) (z-2)=true)
  (hs:totalC a w z b u u i x xs≤c):
  PageC b u a w z l e c:=by
 simp only[pageTest,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hf,hb,hl,hh,he,_,_⟩,hn⟩,hc⟩:=h
 have ha:=fits_sound hf₁
 have ht:=fits_sound hf₂
 refine⟨hf,hb,hl,hh,he,ha,ht,bdr u u i x xs,?_,fun t hw=>bdr_sound he le_rfl hw hc hn⟩
 exact(totalC_eq ha ht u i x xs).le.trans hs
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
section
open Finset Clipped Biv Banner Contact
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w z:ℕ}
variable{L δ i' h' k':ℕ}
section
def hotC(a w z:ℕ):=
 let n:=a+2*w
 let v:=w-3*(z+1)
 decide (2*w≤a∧3*(z+1)≤w ∧
  costFast a w n=n*massFast a w-1*degFast a w ∧
  costFast (a-z-1) v n=n*massFast (a-z-1) v-1*degFast (a-z-1) v)
theorem hotC_sound(h:hotC a w z=true):BalancedC a w z (a+2*w):=by
 simp only[hotC,decide_eq_true_eq] at h
 obtain⟨ha,hw,h₁,h₂⟩:=h
 exact⟨le_rfl,Trim.balance ha (n:=w-3*(z+1)) (by omega) rfl h₁ h₂⟩
def meterTestC(b u a w z m e δ:ℕ):=
 decide (u=6∧b≤a∧u≤w∧2≤z∧m≤a-b+2*(w-u)) &&
  hotC (a-b) (w-u) (z-2) &&
  Tests.check (Trim.testStep a w z b u m e δ) (b+u+1)
theorem meter_soundC(h:meterTestC b u a w z m e δ=true):
  MeterC b u a w z m e δ:=by
 simp only[meterTestC,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨rfl,hb,hu,hz,hm⟩,hg⟩,hj⟩:=h
 exact⟨hb,hu,hz,⟨_,hm,hotC_sound hg⟩,fun _ hx=>
  Trim.checked_step (Tests.checked hj (Nat.lt_succ_of_le hx))⟩
end
section
def GoodC(b u a w z l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z b u n h δ c<creditC l a w z b u n L h
theorem GoodC.linear(hp:0<p+q)
  (hj:OnLine p q i j k)(hh:OnLine p q i' h' k')
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodC b u a w z l m e δ c i i')(h₁:GoodC b u a w z l m e δ c k k'):
  GoodC b u a w z l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (mass (a-b) (w-u) (z-2))).add
  (OnLine.fixed p q (131071*degC a w z))).add (hh.right (derC a w z))).add
  (OnLine.fixed p q (262144*δ))).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (poleC a w z))
 have hs:=(((((ht.right (mass a w z)).add (hj.right (mass (a-b) (w-u) (z-2)))).add
  (OnLine.fixed p q (131071*degC (a-b) (w-u) (z-2)))).add
  (hh.right (derC (a-b) (w-u) (z-2)))).scale (l+1)).add (hh.right (poleC (a-b) (w-u) (z-2)))
 exact hr.below.strict hs hp h₀ h₁
theorem GoodC.trapezoid(hs:allowed 131071 j m e)
  (hi:i=131071*b∨132023*b≤ i)(hj:max i (132023*b)≤j)
  (h₀:GoodC b u a w z l m e δ c i 0)(h₁:GoodC b u a w z l m e δ c (max i (132023*b)) 952)
  (h₂:GoodC b u a w z l m e δ c j 0)(h₃:GoodC b u a w z l m e δ c j 952)
  (hh:h≤952)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodC b u a w z l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=allowed_page hs (hh₀.trans hr) hh
 have hy:=allowed_page hs le_rfl hh
 have hA:=GoodC.linear hp (page_line hh hq hi) hq
  (allowed_page hs (hl.trans hr) (by decide)) hx
  (allowed_page hs hj le_rfl) h₀ h₁
 have hB:=GoodC.linear hp (OnLine.fixed p q j) hq
  (allowed_page hs le_rfl (by decide)) hy
  (allowed_page hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact GoodC.linear hp hr' (OnLine.fixed r s h) hx (allowed_page hs hr hh) hy hA hB
def cornerC(b u a w z l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*massC (a-b) (w-u) (z-2)+131071*fullC a w z+h*partC a w z+262144*δ+c)
  +h*extraC a w z <
  (l+1)*(n*massC a w z+L*massC (a-b) (w-u) (z-2)+131071*fullC (a-b) (w-u) (z-2)+
   h*partC (a-b) (w-u) (z-2))+h*extraC (a-b) (w-u) (z-2))
theorem corner_soundC(ha:Clipped.Fits a w z)(ht:Clipped.Fits (a-b) (w-u) (z-2))(hc:cornerC b u a w z l m e δ c L h=true):
  GoodC b u a w z l m e δ c L h:=by
 unfold GoodC
 dsimp only[debitC,creditC]
 rw[ha.massC,ht.massC,ha.fullC,ht.fullC,ha.partC,ht.partC,ha.extraC,ht.extraC]
 exact of_decide_eq_true hc
end
section
def Block.passesC(b u a w z l d c i:ℕ)(x:Block):=
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (d≤e∧(i=131071*b∨132023*b≤ i)∧max i (132023*b)≤j ∧
  e*(j+178295-131071)+j+131071*(a-b)≤m*178295) &&
  cornerC b u a w z l m e δ c i 0 && cornerC b u a w z l m e δ c (max i (132023*b)) 952 &&
  cornerC b u a w z l m e δ c j 0 && cornerC b u a w z l m e δ c j 952 &&
  meterTestC b u a w z m e δ
def FundsC(b u a w z l d c L h:ℕ):=
 ∃m e δ,d≤e∧allowed (131071+h) L m e∧Funded b u L h l a w z m e δ c
theorem Block.soundC{x:Block}(p:PageC b u a w z l d c)
  (hx:x.passesC b u a w z l d c i=true)(hh:h≤952)(hl:i≤L)(hr:L≤x.top)
  (hd:(131071+h)*b≤L):
  FundsC b u a w z l d c L h:=by
 rcases x with ⟨m,e,j,δ⟩
 simp only[passesC,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178295-(131071+h)≤j+178295-131071 by omega)
  unfold limitAt
  omega
 exact⟨m,e,δ,he,allowed_page ha hr hh,meter_soundC hm,p.large,p.residual,p.labels,hw,
  GoodC.trapezoid ha hi hj (corner_soundC p.large p.residual h₀)
   (corner_soundC p.large p.residual h₁) (corner_soundC p.large p.residual h₂)
   (corner_soundC p.large p.residual h₃) hh hl hr hd⟩
def PlanC(b u:ℕ):= ∃a w z l d c,PageC b u a w z l d c ∧
 ∀h L,h≤952→(131071+h)*b≤L→ L≤(b+u)*178295→FundsC b u a w z l d c L h
def CoverageC(b u a w z l d c i j:ℕ):=
 ∀h L,h≤952→(131071+h)*b≤L→i≤L→ L<j→FundsC b u a w z l d c L h
def packC(b u a w z l d c j:ℕ):ℕ→ List Block→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.passesC b u a w z l d c i && packC b u a w z l d c j (x.top+1) xs
theorem agreeC{xs:List Block}(p:PageC b u a w z l d c)
  (hx:packC b u a w z l d c j i xs=true):CoverageC b u a w z l d c i j:=by
 induction xs generalizing i with
 | nil=>
  rw[packC,decide_eq_true_eq] at hx
  intro h L hh hd hl hr
  omega
 | cons x xs ih=>
  rw[packC,Bool.and_eq_true] at hx
  intro h L hh hd hl hr
  by_cases he:L≤x.top
  · exact x.soundC p hx.1 hh hl he hd
  exact ih hx.2 h L hh hd (by omega) hr
theorem CoverageC.join(h₀:CoverageC b u a w z l d c i j)(h₁:CoverageC b u a w z l d c j k):
  CoverageC b u a w z l d c i k:=by
 intro h L hh hd hl hr
 rcases lt_or_ge L j with he|he
 · exact h₀ h L hh hd hl he
 exact h₁ h L hh hd he hr
theorem assembleC(p:PageC b u a w z l d c)
  (hg:CoverageC b u a w z l d c (131071*b) ((b+u)*178295+1)):PlanC b u:=by
 refine⟨a,w,z,l,d,c,p,fun h L hh hd hr=>hg h L hh hd ?_ (Nat.lt_succ_of_le hr)⟩
 exact(Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd
end
end
section
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem rejectC{z₀:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  (hm:u₁=5→ pderiv 2 (pderiv 3 H)≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:PageC b u₁ a w z₀ l e c)
  (hs:Suitable b u₁ a w l e (Banner.width H) n r)
  (hd:d≤952)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47224*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho⟩:=hs
 obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
 refine(hcost.toll hp page.bound hμ hk).not_gt
  (select hh g hn page.floor hp hr hm hφ hf ρ h₀ hroof page.small page.bound
   hμ hk hτ hu ?_)
 intro z hz i j hij
 have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
 have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
 have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
 have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
 obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47224:ℕ)≤κ)
  h₂ hμ.le h₃ h₄ hij
 exact ht z hz i j h₅ h₆
end
end
end Aster71.Swell
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section DoubleGuard
set_option autoImplicit false
/- AsterPlaneGuard71 -/
section
/-! Guard the aggregate resultant argument with the weighted degree of the last two jets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
open DoubleCut
variable{Z₀ J M:ℕ}
theorem pair_total(hφ:Fractions φ.toRingHom)(hh:h≠0)(hf:f∈parts h)
  (hp:h∈roofC φ l a b Z₀ J M n)(i:ℕ):
  Ribbon φ (fun _=>1) (f.coeff i) (copies h f) a:=by
 apply ribbon_factor hφ hh hf _ i
 refine cloud_le.mpr fun j=> ?_
 obtain⟨P,hP,he⟩:=(Banner.mem_palette.mp hp).2 j
 have hv:WeightCap (fun _=>1) a P:=by
  intro x hx
  rw[←Finsupp.degree_eq_weight_one]
  exact(strip_memC.mp (tail_memC.mp hP x hx)).1
 exact⟨P,hv,hv,he⟩
theorem pair_cap(hp:h∈roofC φ r a b Z₀ J M (n+1)):
  cloud E h≤sheet φ (DoubleCut.rate M) (DoubleCut.rate M) n n:=by
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(Banner.mem_palette.mp hp).2 i
 have hv:WeightCap (DoubleCut.rate M) n P:=fun x hx=>
  Nat.le_of_lt_succ (strip_memC.mp (tail_memC.mp hP x hx)).2.2.2.2
 exact⟨P,hv,hv,he⟩
theorem pair_guarded[CharP Φ p](hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*a<p)
  (hm:Multiplicity φ δ l)(hu:6*n<6*l*(k+1))
  (hh:h≠0)(hr:h∈roofC φ r a b Z₀ J M (n+1))
  (hM:M=2∨M=3)(hW:spanIndex M H=2*M):Guarded E δ h k:=by
 intro f hf he hk i
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 refine constant_of_fixed hp hφ hn hd hv (pair_total hφ hh hf hr i) (copies_pos hf) ht ?_ hz
 by_contra hx
 obtain⟨u,hi⟩:=hm _ hz hx
 have h₂:DoubleCut.rate M 2=2:=by rcases hM with rfl|rfl<;>decide
 have h₃:DoubleCut.rate M 3=M:=by rcases hM with rfl|rfl<;>decide
 have hc:Cut φ 2 (DoubleCut.rate M) (2*M):=
  make_cut (by decide) (by omega) (by omega) (Koala73.Loom.cap_equiv.mp hW.le)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.width_bound hφ (ribbon_factor hφ hh hf (pair_cap hr) i) (trans_block hx hi)
 rw[h₂,h₃,mul_comm _ (2*M)] at hw
 have he:=Nat.le_of_mul_le_mul_left hw (by omega)
 have:=(Nat.mul_le_mul_left (6*l) hk).trans (show 6*l*copies h f≤6*n by
  rw[mul_assoc];omega)
 exact hu.not_ge this
end Aster71.Plane
end
end
end DoubleGuard
section BevelRows
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut Biv Banner Contact
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w z q₀ r₀:ℕ}
variable{L δ i' h' k':ℕ}
structure WindowFit(a w z q₀:ℕ):Prop where
 cap:Clipped.Fits a w z
 large:2*z+2≤q₀
 small:2*q₀≤w
 short:w≤2*q₀+z
def rowSeries(f:ℕ→ℕ)(w u q r i x:ℕ):List Node→ℕ
 | []=>Contact.loop (fun n=>f (r+n)*x) (w+1-r)
 | ⟨j,y⟩ :: xs=>
  let s:=max r (stop w u q j)
  Contact.loop (fun n=>
   let t:=r+n
   f t*(x+(q*t/(6*radius u)-i)*(y-x)/(j-i))) (s-r) +
   rowSeries f w u q s j y xs
theorem rowSeries_eq(f:ℕ→ℕ)(hq:0<q)(hr:r≤w+1)(i x:ℕ)(xs:List Node):
  rowSeries f w u q r i x xs =
   ∑t∈Ico r (w+1),f t*bdr u q i x xs t:=by
 induction xs generalizing r i x with
 | nil=>
  rw[rowSeries,Contact.loop_eq,sum_Ico_eq_sum_range]
  rfl
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  have hi:r≤max r (stop w u q j):=le_max_left _ _
  have he:stop w u q j≤w+1:=min_le_left ..
  have hs:max r (stop w u q j)≤w+1:=max_le hr he
  rw[rowSeries,←sum_Ico_consecutive _ hi hs,ih hs,Contact.loop_eq]
  refine congrArg₂ (·+·) ?_ ?_
  · rw[sum_Ico_eq_sum_range]
    refine sum_congr rfl fun n hn=> ?_
    have ht:r+n<stop w u q j:=by rw[mem_range] at hn;omega
    rw[bdr,march,ite_eq_left ((stop_iff hq (ht.trans_le he)).mp ht)]
  · refine sum_congr rfl fun t ht=> ?_
    obtain⟨hb,ht⟩:=mem_Ico.mp ht
    have hj:=(le_max_right r (stop w u q j)).trans hb
    simp only[bdr,march,ite_eq_right (mt (stop_iff hq ht).mpr (not_lt.mpr hj))]
end Aster71.Swell
end
end BevelRows
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section BevelQuartic
/-! A quadrature rule on finite progressions, with no polynomial extrapolation
assumptions outside the interval being summed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def Cubic(n:ℕ)(f:ℕ→ℤ):Prop:=
 ∃A B C D:ℤ, ∀k<n,f k=A+B*(k:ℤ)+C*(k:ℤ)^2+D*(k:ℤ)^3
theorem Cubic.zero{f:ℕ→ℤ}(h:∀k<n,f k=0):Cubic n f:=by
 exact⟨0,0,0,0,fun k hk=>by rw[h k hk];ring⟩
theorem Cubic.sub{f g:ℕ→ℤ}(hf:Cubic n f)(hg:Cubic n g):
  Cubic n (fun k=>f k-g k):=by
 obtain⟨a,b,c,d,hf⟩:=hf
 obtain⟨e,h,i,j,hg⟩:=hg
 exact⟨a-e,b-h,c-i,d-j,fun k hk=>by dsimp only;rw[hf k hk,hg k hk];ring⟩
def newtonSum(n a b c d e:ℤ):=
 120*n*a+60*n*(n-1)*(b-a)+20*n*(n-1)*(n-2)*(c-2*b+a) +
  5*n*(n-1)*(n-2)*(n-3)*(d-3*c+3*b-a) +
  n*(n-1)*(n-2)*(n-3)*(n-4)*(e-4*d+6*c-4*b+a)
theorem newton_eval(a b c d e:ℤ)(n:ℕ):
  let f:=fun k:ℕ=>a+b*(k:ℤ)+c*(k:ℤ)^2+d*(k:ℤ)^3+e*(k:ℤ)^4
  120*(∑k∈range n,f k)=newtonSum n (f 0) (f 1) (f 2) (f 3) (f 4):=by
 dsimp only
 induction n with
 | zero=>simp[newtonSum]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  unfold newtonSum
  push_cast
  ring
def quadrature(f:ℕ→ℤ)(n:ℕ):=
 newtonSum n (f 0) (f 1) (f 2) (f 3) (f 4)
theorem quadrature_eq{f:ℕ→ℤ}(hf:Cubic n f)(x y:ℤ):
  120*(∑k∈range n,f k*(x+y*(k:ℤ))) =
   quadrature (fun k=>f k*(x+y*(k:ℤ))) n:=by
 by_cases h:n≤4
 · interval_cases n<;>simp only[sum_range_succ,sum_range_zero,quadrature,newtonSum]<;>push_cast<;>ring
 obtain⟨a,b,c,d,hf⟩:=hf
 let g:=fun k:ℕ=>a*x+(a*y+b*x)*(k:ℤ)+(b*y+c*x)*(k:ℤ)^2+(c*y+d*x)*(k:ℤ)^3+(d*y)*(k:ℤ)^4
 have he (k:ℕ) (hk:k<n):f k*(x+y*(k:ℤ))=g k:=by
  rw[hf k hk]
  unfold g
  ring
 rw[sum_congr rfl (fun k hk=>he k (mem_range.mp hk))]
 unfold quadrature
 dsimp only
 rw[he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 (by omega)]
 exact newton_eval _ _ _ _ _ n
def many(n h r:ℕ):=(n+h-1-r)/h
theorem within(hh:0<h)(hr:r<h):
  k<many n h r↔r+h*k<n:=by
 unfold many
 rw[←Nat.succ_le_iff,Nat.le_div_iff_mul_le hh,Nat.succ_mul,Nat.mul_comm k]
 omega
theorem residue_sum(f:ℕ→ℤ)(hh:0<h)(n:ℕ):
  (∑k∈range n,f k) =
   ∑r∈range h,∑k∈range (many n h r),f (r+h*k):=by
 rw[sum_sigma']
 symm
 refine sum_bij (fun z _=>z.1+h*z.2) ?_ ?_ ?_ (fun _ _=>rfl)
 · rintro ⟨r,k⟩ hk
   rw[mem_sigma,mem_range,mem_range] at hk
   exact mem_range.mpr ((within hh hk.1).mp hk.2)
 · rintro ⟨r,k⟩ hk ⟨s,j⟩ hj he
   simp only[mem_sigma,mem_range] at hk hj
   change r+h*k=s+h*j at he
   have hs:=congrArg (·%h) he
   rw[Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk.1,
    Nat.mod_eq_of_lt hj.1] at hs
   subst s
   exact congrArg (Sigma.mk r) (Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel he))
 · intro k hk
   have hr:k%h<h:=Nat.mod_lt _ hh
   have he:=Nat.mod_add_div k h
   refine⟨⟨k%h,k/h⟩,mem_sigma.mpr ⟨mem_range.mpr hr,mem_range.mpr ((within hh hr).mpr ?_)⟩,he⟩
   rw[he]
   exact mem_range.mp hk
end Aster71.Swell
end
end BevelQuartic
section BevelGrid
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
def Series(f:ℕ→ℤ)(h i j:ℕ):=
 ∀r<h,Cubic (many (j-i) h r) (fun k=>f (i+r+h*k))
theorem Series.sub{f g:ℕ→ℤ}(hf:Series f h i j)(hg:Series g h i j):
  Series (fun k=>f k-g k) h i j:=fun r hr=>(hf r hr).sub (hg r hr)
def iSum(f:ℕ→ℤ):ℕ→ℤ
 | 0=>0
 | k+1=>iSum f k+f k
theorem iSum_eq(f:ℕ→ℤ)(n:ℕ):iSum f n= ∑k∈range n,f k:=by
 induction n with
 | zero=>simp[iSum]
 | succ n ih=>rw[iSum,ih,sum_range_succ]
def gridSum(f:ℕ→ℤ)(h i j:ℕ)(A B:ℤ):=
 iSum (fun r=>
  quadrature (fun k=>let t:=i+r+h*k;f t*(A+B*t)) (many (j-i) h r)) h
theorem grid_eq{f:ℕ→ℤ}(hh:0<h)(hf:Series f h i j)(A B:ℤ):
  120*(∑t∈Ico i j,f t*(A+B*t))=gridSum f h i j A B:=by
 rw[sum_Ico_eq_sum_range,residue_sum _ hh,mul_sum,gridSum,iSum_eq]
 refine sum_congr rfl fun r hr=> ?_
 have he (k:ℕ):A+B*(↑(i+(r+h*k)):ℤ)=A+B*(↑(i+r):ℤ)+B*h*k:=by push_cast;ring
 have hv:=quadrature_eq (hf r (mem_range.mp hr)) (A+B*(↑(i+r):ℤ)) (B*h)
 dsimp only at hv ⊢
 simp_rw [←add_assoc i r]
 simp_rw [←add_assoc i r] at he
 simp_rw [he]
 exact hv
def LinearOn(n:ℕ)(f:ℕ→ℕ):Prop:=
 ∃a b:ℤ, ∀k<n,(f k:ℤ)=a+b*k
theorem LinearOn.integrate{f g t:ℕ→ℕ}(hf:LinearOn n f)(hg:LinearOn n g)(ht:LinearOn n t):
  Cubic n (fun k=>DoubleCut.integrated (f k) (g k) (t k)):=by
 obtain⟨a,b,hf⟩:=hf
 obtain⟨c,d,hg⟩:=hg
 obtain⟨e,x,ht⟩:=ht
 let A:=6*c*a+9*c+7+3*e*a-e^2-3*e*c-3*a^2
 let B:=6*(c*b+d*a)+9*d+3*(e*b+x*a)-2*e*x-3*(e*d+x*c)-6*a*b
 let C:=6*d*b+3*x*b-x^2-3*x*d-3*b^2
 refine⟨e*A,x*A+e*B,x*B+e*C,x*C,fun k hk=> ?_⟩
 dsimp only[DoubleCut.integrated,A,B,C]
 rw[hf k hk,hg k hk,ht k hk]
 ring
theorem LinearOn.triple{f g t:ℕ→ℕ}(hf:LinearOn n f)(hg:LinearOn n g)(ht:LinearOn n t):
  Cubic n (fun k=>3*(f k:ℤ)*g k*t k):=by
 obtain⟨a,b,hf⟩:=hf
 obtain⟨c,d,hg⟩:=hg
 obtain⟨e,x,ht⟩:=ht
 refine⟨3*a*c*e,3*(b*c*e+a*d*e+a*c*x),3*(b*d*e+a*d*x+b*c*x),3*b*d*x,fun k hk=> ?_⟩
 dsimp only
 rw[hf k hk,hg k hk,ht k hk]
 ring
theorem Cubic.congr{f g:ℕ→ℤ}(hf:Cubic n f)(h:∀k<n,g k=f k):Cubic n g:=by
 obtain⟨a,b,c,d,hf⟩:=hf
 exact⟨a,b,c,d,fun k hk=>(h k hk).trans (hf k hk)⟩
end Aster71.Swell
end
end BevelGrid
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Polynomial
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}
variable{f g:ℕ→ℤ}
/-- A polynomial description is required only on the indicated finite progression. -/
def SeriesFit(n d:ℕ)(f:ℕ→ℤ):Prop:=
 ∃P:Polynomial ℤ,P.natDegree≤d∧ ∀k<n,f k=P.eval (k:ℤ)
theorem fixed(x:ℤ):SeriesFit n 0 (fun _=>x):=
 ⟨C x,by simp,fun k _=>by simp⟩
theorem LinearOn.fits{v:ℕ→ℕ}(hv:LinearOn n v):
  SeriesFit n 1 (fun i=>(v i:ℤ)):=by
 obtain⟨a,b,hv⟩:=hv
 refine⟨C a+C b*Polynomial.X,(natDegree_add_le _ _).trans (max_le (by simp)
  (natDegree_mul_le.trans (by simp))),fun i hi=> ?_⟩
 dsimp only;simp only[hv i hi,eval_add,eval_mul,eval_C,eval_X]
theorem SeriesFit.add(h:SeriesFit n a f)(j:SeriesFit n b g):SeriesFit n (max a b) (fun i=>f i+g i):=by
 obtain⟨p,hp,ep⟩:=h
 obtain⟨q,hq,eq⟩:=j
 exact⟨p+q,(natDegree_add_le _ _).trans (max_le_max hp hq),
  fun i hi=>by dsimp only;rw[ep i hi,eq i hi,eval_add]⟩
theorem SeriesFit.sub(h:SeriesFit n a f)(j:SeriesFit n b g):SeriesFit n (max a b) (fun i=>f i-g i):=by
 obtain⟨p,hp,ep⟩:=h
 obtain⟨q,hq,eq⟩:=j
 exact⟨p-q,(natDegree_sub_le _ _).trans (max_le_max hp hq),
  fun i hi=>by dsimp only;rw[ep i hi,eq i hi,eval_sub]⟩
theorem SeriesFit.mul(h:SeriesFit n a f)(j:SeriesFit n b g):SeriesFit n (a+b) (fun i=>f i*g i):=by
 obtain⟨p,hp,ep⟩:=h
 obtain⟨q,hq,eq⟩:=j
 exact⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),
  fun i hi=>by dsimp only;rw[ep i hi,eq i hi,eval_mul]⟩
theorem SeriesFit.sq(h:SeriesFit n a f):SeriesFit n (a+a) (fun i=>f i^2):=by
 simpa only[pow_two] using h.mul h
theorem SeriesFit.congr(h:SeriesFit n a f)(he:∀k<n,g k=f k):SeriesFit n a g:=by
 obtain⟨p,hp,ep⟩:=h
 exact⟨p,hp,fun k hk=>(he k hk).trans (ep k hk)⟩
theorem SeriesFit.cubic(h:SeriesFit n 3 f):Cubic n f:=by
 obtain⟨p,hp,ep⟩:=h
 refine⟨p.coeff 0,p.coeff 1,p.coeff 2,p.coeff 3,fun k hk=> ?_⟩
 rw[ep k hk,eval_eq_sum_range' (show p.natDegree<4 from Nat.lt_succ_of_le hp)]
 simp[sum_range_succ]
def newton6(n a b c d e f:ℤ):=
 6*newtonSum n a b c d e +
  n*(n-1)*(n-2)*(n-3)*(n-4)*(n-5)*(f-5*e+10*d-10*c+5*b-a)
def sample6(f:ℕ→ℤ)(n:ℕ):=
 newton6 n (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
theorem sum6(a b c d e x:ℤ)(n:ℕ):
  let g:=fun k:ℕ=>a+b*(k:ℤ)+c*(k:ℤ)^2+d*(k:ℤ)^3+e*(k:ℤ)^4+x*(k:ℤ)^5
  720*(∑k∈range n,g k)=sample6 g n:=by
 dsimp only
 induction n with
 | zero=>simp[sample6,newton6,newtonSum]
 | succ n ih=>
  rw[sum_range_succ,mul_add,ih]
  unfold sample6 newton6 newtonSum
  push_cast
  ring
theorem sample6_eq(hf:SeriesFit n 5 f):
  720*(∑k∈range n,f k)=sample6 f n:=by
 by_cases h:n≤5
 · interval_cases n<;>simp only[sum_range_succ,sum_range_zero,sample6,newton6,newtonSum]<;>push_cast<;>ring
 obtain⟨p,hp,ep⟩:=hf
 let g:=fun k:ℕ=>p.coeff 0+p.coeff 1*(k:ℤ)+p.coeff 2*(k:ℤ)^2+
  p.coeff 3*(k:ℤ)^3+p.coeff 4*(k:ℤ)^4+p.coeff 5*(k:ℤ)^5
 have he (k:ℕ) (hk:k<n):f k=g k:=by
  rw[ep k hk,eval_eq_sum_range' (show p.natDegree<6 from Nat.lt_succ_of_le hp)]
  simp[sum_range_succ,g]
 rw[sum_congr rfl (fun k hk=>he k (mem_range.mp hk))]
 unfold sample6
 rw[he 0 (by omega),he 1 (by omega),he 2 (by omega),he 3 (by omega),he 4 (by omega),he 5 (by omega)]
 exact sum6 _ _ _ _ _ _ n
def fifthPanel(f:ℕ→ℤ)(i j:ℕ):=
 iSum (fun r=>sample6 (fun k=>f (i+r+2*k)) (many (j-i) 2 r)) 2
theorem fifthPanel_eq(h:∀r<2,SeriesFit (many (j-i) 2 r) 5 (fun k=>f (i+r+2*k))):
  fifthPanel f i j=720*(∑t∈Ico i j,f t):=by
 rw[sum_Ico_eq_sum_range,residue_sum _ (by decide:0<2),mul_sum,fifthPanel,iSum_eq]
 refine sum_congr rfl fun r hr=> ?_
 simp_rw [←add_assoc i r]
 exact(sample6_eq (h r (mem_range.mp hr))).symm
end Aster71.Swell
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section BevelRate
/-! Charge each interval at the rational chord before taking the integer
part. The resulting overestimate is strictly less than one unit per
multiplicity. A branch boundary may cut a chord in several pieces. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}
structure RowPlan where
  eval : ℕ → ℤ
  stride : ℕ
  valid : ℕ → ℕ → Bool
  breaks : List ℕ
namespace RowPlan
variable {P : RowPlan} {g R : ℕ → ℕ} {A B : ℤ} {ks : List ℕ}
structure Sound (P : RowPlan) (g : ℕ → ℕ) : Prop where
  pos : 0<P.stride
  clear : ∀ t, P.eval t=6*(g t:ℤ)
  series : ∀ i j, P.valid i j=true → Series P.eval P.stride i j
def leaf (P : RowPlan) (i j : ℕ) (A B : ℤ) (d : ℕ) :=
  (gridSum P.eval P.stride i j A B).toNat / (720*d)
theorem leaf_sound (h : P.Sound g) (hc : P.valid i j=true) (hd : 0<d)
    (ht : ∀ t ∈ Ico i j, (R t:ℤ)*d ≤ A+B*t) :
    (∑ t ∈ Ico i j,g t*R t) ≤ P.leaf i j A B d := by
  apply (Nat.le_div_iff_mul_le (by omega : 0<720*d)).mpr
  apply Int.ofNat_le.mp
  rw [Int.toNat_of_nonneg] <;> rw [←grid_eq h.pos (h.series i j hc)]
  · rw [Nat.cast_mul,Nat.cast_sum,sum_mul,mul_sum]
    refine sum_le_sum fun t ht' => ?_
    rw [h.clear,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    have hx := mul_le_mul_of_nonneg_left (ht t ht') (Nat.cast_nonneg (α:=ℤ) (g t))
    linear_combination 720*hx
  · refine mul_nonneg (by decide) (sum_nonneg fun t ht' => ?_)
    rw [h.clear]
    exact mul_nonneg (by positivity) ((by positivity : (0:ℤ) ≤ R t*(d:ℤ)).trans (ht t ht'))
def add : Option ℕ → Option ℕ → Option ℕ
  | some x, some y => some (x+y)
  | _, _ => none
theorem add_some {p q : Option ℕ} (h : add p q=some c) :
    ∃ a b,p=some a ∧ q=some b ∧ c=a+b := by
  cases p <;> cases q <;> simp [add] at *
  exact h.symm
def splitSum (P : RowPlan) (j : ℕ) (A B : ℤ) (d : ℕ) : ℕ → List ℕ → Option ℕ
  | i, [] => if i=j then some 0 else if P.valid i j then some (P.leaf i j A B d) else none
  | i, k::ks =>
    if i=j then some 0 else
    if P.valid i j then some (P.leaf i j A B d) else
    if i<k ∧ k<j then
      if P.valid i k then (P.splitSum j A B d k ks).map (P.leaf i k A B d + ·) else none
    else P.splitSum j A B d i ks
theorem split_sound (h : P.Sound g) (hd : 0<d) (hh : P.splitSum j A B d i ks=some c)
    (ht : ∀ t ∈ Ico i j, (R t:ℤ)*d ≤ A+B*t) :
    (∑ t ∈ Ico i j,g t*R t) ≤ c := by
  induction ks generalizing i c with
  | nil =>
    rw [splitSum] at hh
    split at hh
    · subst i;simp
    split at hh
    · cases hh;exact leaf_sound h ‹_› hd ht
    contradiction
  | cons k ks ih =>
    rw [splitSum] at hh
    split at hh
    · subst i;simp
    split at hh
    · cases hh;exact leaf_sound h ‹_› hd ht
    split at hh
    · rename_i hv
      split at hh
      · rename_i hk
        obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hh
        rw [←sum_Ico_consecutive _ hv.1.le hv.2.le]
        refine add_le_add (leaf_sound h hk hd ?_) (ih hb ?_) <;>
          intro t h₁ <;> apply ht <;> rw [mem_Ico] at * <;> omega
      contradiction
    exact ih hh ht
end RowPlan
end Aster71.Swell
end
end BevelRate
section BevelMarch
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ}
namespace RowPlan
variable {P : RowPlan} {g R : ℕ → ℕ} {xs : List Node}
def constantSum (P : RowPlan) (s t x : ℕ) := P.splitSum t x 0 1 s P.breaks
theorem constant_sound (h : P.Sound g) (hh : P.constantSum s t x=some c) :
    (∑ k ∈ Ico s t,g k*x) ≤ c := by
  refine split_sound h (by decide : 0<1) hh (R:=fun _ => x) ?_
  intro k hk
  simp
def chordSum (P : RowPlan) (s t i x j y : ℕ) :=
  let a := min t (max s i)
  let d := j-i
  let b := y-x
  add (P.constantSum s a x) (P.splitSum t ((x:ℤ)*d-(i:ℤ)*b) b d a P.breaks)
theorem chord_sound (h : P.Sound g) (hs : s≤t) (hi : i<j)
    (hh : P.chordSum s t i x j y=some c) :
    (∑ k ∈ Ico s t,g k*(x+(k-i)*(y-x)/(j-i))) ≤ c := by
  let a := min t (max s i)
  obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
  have ha : s≤a := le_min hs (le_max_left ..)
  have ht : a≤t := min_le_left ..
  rw [←sum_Ico_consecutive _ ha ht]
  refine add_le_add ?_ (split_sound h (by omega : 0<j-i) hn ?_)
  · refine le_trans (le_of_eq ?_) (constant_sound h hm)
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    try dsimp only [a] at hk
    simp [show k-i=0 by omega]
  intro k hk
  rw [mem_Ico] at hk
  have hi' : i≤k := by dsimp only [a] at hk;omega
  have hb : (↑((k-i)*(y-x)/(j-i)):ℤ)*↑(j-i) ≤ (↑(k-i):ℤ)*↑(y-x) := by
    exact_mod_cast Nat.div_mul_le_self ((k-i)*(y-x)) (j-i)
  rw [Nat.cast_sub hi'] at hb
  rw [Nat.cast_add]
  linear_combination hb
def full (P : RowPlan) (w s i x : ℕ) : List Node → Option ℕ
  | [] => P.constantSum s (w+1) x
  | ⟨j,y⟩::xs =>
    let r := max s (min (w+1) (j+1))
    if i<j then add (P.chordSum s r i x j y) (P.full w r j y xs) else none
theorem full_sound (h : P.Sound g) (hs : s≤w+1) (hh : P.full w s i x xs=some c) :
    (∑ k ∈ Ico s (w+1),g k*march k i x xs) ≤ c := by
  induction xs generalizing c s i x with
  | nil =>
    simp only [march]
    exact constant_sound h hh
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [full] at hh
    split at hh
    · rename_i hi
      let r := max s (min (w+1) (j+1))
      obtain ⟨m,n,hm,hn,rfl⟩ := add_some hh
      have ha : s≤r := le_max_left ..
      have ht : r≤w+1 := max_le hs (min_le_left ..)
      rw [←sum_Ico_consecutive _ ha ht]
      refine add_le_add (le_trans (le_of_eq ?_) (chord_sound h ha hi hm)) (le_trans (le_of_eq ?_) (ih ht hn))
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_Ico] at hk
        try dsimp only [r] at hk
        rw [march,ite_eq_left (by omega : k≤j)]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk
      try dsimp only [r] at hk
      rw [march,ite_eq_right (by omega : ¬k≤j)]
    contradiction
end RowPlan
end Aster71.Swell
end
end BevelMarch
end
