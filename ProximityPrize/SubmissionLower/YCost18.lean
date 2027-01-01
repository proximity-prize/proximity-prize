import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.Grid01
import ProximityPrize.SubmissionLower.ScalarGrid
import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.JetFacet
import ProximityPrize.SubmissionLower.Slateord7_3
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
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
  (hi:i=131071*b∨131994*b≤ i)(hj:max i (131994*b)≤j)
  (h₀:GoodC b u a w z l m e δ c i 0)(h₁:GoodC b u a w z l m e δ c (max i (131994*b)) 923)
  (h₂:GoodC b u a w z l m e δ c j 0)(h₃:GoodC b u a w z l m e δ c j 923)
  (hh:h≤923)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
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
 decide (d≤e∧(i=131071*b∨131994*b≤ i)∧max i (131994*b)≤j ∧
  e*(j+178286-131071)+j+131071*(a-b)≤m*178286) &&
  cornerC b u a w z l m e δ c i 0 && cornerC b u a w z l m e δ c (max i (131994*b)) 923 &&
  cornerC b u a w z l m e δ c j 0 && cornerC b u a w z l m e δ c j 923 &&
  meterTestC b u a w z m e δ
def FundsC(b u a w z l d c L h:ℕ):=
 ∃m e δ,d≤e∧allowed (131071+h) L m e∧Funded b u L h l a w z m e δ c
theorem Block.soundC{x:Block}(p:PageC b u a w z l d c)
  (hx:x.passesC b u a w z l d c i=true)(hh:h≤923)(hl:i≤L)(hr:L≤x.top)
  (hd:(131071+h)*b≤L):
  FundsC b u a w z l d c L h:=by
 rcases x with ⟨m,e,j,δ⟩
 simp only[passesC,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-131071 by omega)
  unfold limitAt
  omega
 exact⟨m,e,δ,he,allowed_page ha hr hh,meter_soundC hm,p.large,p.residual,p.labels,hw,
  GoodC.trapezoid ha hi hj (corner_soundC p.large p.residual h₀)
   (corner_soundC p.large p.residual h₁) (corner_soundC p.large p.residual h₂)
   (corner_soundC p.large p.residual h₃) hh hl hr hd⟩
def PlanC(b u:ℕ):= ∃a w z l d c,PageC b u a w z l d c ∧
 ∀h L,h≤923→(131071+h)*b≤L→ L≤(b+u)*178286→FundsC b u a w z l d c L h
def CoverageC(b u a w z l d c i j:ℕ):=
 ∀h L,h≤923→(131071+h)*b≤L→i≤L→ L<j→FundsC b u a w z l d c L h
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
  (hg:CoverageC b u a w z l d c (131071*b) ((b+u)*178286+1)):PlanC b u:=by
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
  (hd:d≤923)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47215*j+d*i≤r→hazard u₁*j≤m →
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
 obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47215:ℕ)≤κ)
  h₂ hμ.le h₃ h₄ hij
 exact ht z hz i j h₅ h₆
end
end
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1600000
namespace Aster71.Hinge
open Finset
variable{a w p P R b m k v r t j u δ:ℕ}
theorem odd_tail(hR:0<R)(hv:m+P+R≤a+v):
  tail a m P R≤tail a m P (R-1)+(R+1)*triangle (v-1):=by
 unfold tail
 rw[sum_range_succ']
 rw[Nat.sub_zero,show R-1+1=R by omega]
 refine Nat.add_le_add (sum_le_sum fun i hi=> ?_) ?_
 · rw[show R-(i+1)=R-1-i by omega]
 unfold tailLoss
 rw[show(R+1)*triangle (v-1)= ∑_∈range (R+1),triangle (v-1) by rw[sum_const,card_range,smul_eq_mul]]
 exact sum_le_sum fun i _=>(loss_mono _ (by omega:m+P+R-(a+2*i)≤v)).trans (budget_loss ..)
def spare(w p:ℕ):=2*tri (w/2-p)
theorem odd_correction(hw:w%2=1)(hp:2*p≤w):
  correction a w p m≤correction a (w-1) p m +
   spare w p*triangle (peak a w p m-1):=by
 rw[correction,correction,spare,tri_eq,triangle,show(w-1)/2=w/2 by omega,
  mul_sum,sum_mul,←sum_add_distrib]
 refine sum_le_sum fun i hi=> ?_
 rw[mem_range] at hi
 rw[show w-1-2*(p+1+i)=w-2*(p+1+i)-1 by omega,
   show 2*(w/2-p-i)=w-2*(p+1+i)+1 by omega]
 exact odd_tail (by omega) (by unfold peak;omega)
def budgetPair(a w p m b u r j:ℕ):=
 if u=6 then budgetTail a w p m b r j else
  budgetTail a (w-1) p m b r j+spare w p*tri (peak a w p m-1)
theorem pair_correction(hp:3≤p)(hw:2*(p+1)+1≤w)(hb:b≤a)(hj:j≤m)
  (hu:u=6∨u=7∧w%2=1)(hr:r=2∨r=3):
  correction a w p m≤correction (a-b) (w-u) (p-r) (m-j)+budgetPair a w p m b u r j:=by
 unfold budgetPair
 rcases hu with rfl|⟨rfl,ho⟩
 · rw[if_pos rfl]
   exact both hp (by omega) hb hj hr
 rw[if_neg (by decide:¬ (7:ℕ)=6),tri_eq,←Nat.add_assoc,show w-7=w-1-6 by omega]
 exact(odd_correction ho (by omega)).trans
  (Nat.add_le_add_right (both hp (by omega) hb hj hr) _)
def pairFee(a w k m b u t j:ℕ):=
 Trim.changeFee (w-3*(k+1)) (w-u-3*(k-t+1)) (Trim.arg w m a k)
  (Trim.arg (w-u) (m-j) (a-b) (k-t))
def pairApproved(a w k p b u t r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧w-u-3*(k-t+1)≤w-3*(k+1)∧3≤p∧2*(p+1)+1≤w ∧
   (u=6∨u=7∧w%2=1)∧(r=2∨r=3) ∧
   value a w k p m+12*(pairFee a w k m b u t j+budgetPair a w p m b u r j:ℕ) ≤
   12*(δ:ℤ)+value (a-b) (w-u) (k-t) (p-r) (m-j))
theorem pairApproved_le(h:pairApproved a w k p b u t r m δ j=true):
  bill a w k p m≤δ+bill (a-b) (w-u) (k-t) (p-r) (m-j):=by
 simp only[pairApproved,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨h₁,h₂⟩,hb,hj,hk,hp,hw,hu,hr,hg⟩:=h
 have x:=bill_value (allowed_scope h₁)
 have y:=bill_value (allowed_scope h₂)
 have he:=pair_correction hp hw hb hj hu hr
 have hf:Trim.errorFix (a-b) (w-u) (k-t) (m-j)≤Trim.errorFix a w k m+pairFee a w k m b u t j:=by
  unfold Trim.errorFix pairFee
  exact Trim.change_bound hk (Nat.sub_le k t)
 omega
end Aster71.Hinge
end
section
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
set_option backward.isDefEq.respectTransparency false
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def modelTest(a w z p:ℕ):Bool:=
 if w≤z then decide (w≤a∧w≤2*p+1)
 else fitsTest a w z && decide (w≤2*p+1∨(2*p≤w∧(3*z≤w∧z+2≤p∧2*w≤5*p+4)∧w≤2*p+z))
theorem modelTest_sound(hh:modelTest a w z p=true):Model a w z p:=by
 unfold modelTest at hh
 split at hh
 next h=>
  rw[decide_eq_true_eq] at hh
  exact .plain hh.1 hh.2 h
 rw[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨h,hp|⟨h₁,h₂,h₃⟩⟩:=hh
 · exact .cropped hp (fits_sound h)
 exact .both h₁ h₂ h₃ (fits_sound h)
def hotTest(a w z p m:ℕ):=
 if w≤z then decide (w≤a∧w≤2*p+1) && hot a w m
 else decide (m≤a+2*w∧(w≤2*p+1∨(2*p≤w∧(3*z≤w∧z+2≤p∧2*w≤5*p+4)∧w≤2*p+z))) &&
  hotC a w z
theorem hotTest_sound(hh:hotTest a w z p m=true):
  ∃n,m≤n∧DoubleCut.BalancedC a w z p n:=by
 unfold hotTest at hh
 split at hh
 next hz=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain⟨n,hm,hb⟩:=hot_sound hh.1.1 hh.2
  exact⟨n,hm,full_balance hh.1.2 hz hb⟩
 rw[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hm,hp⟩,hc⟩:=hh
 have h:=hotC_sound hc
 refine⟨_,hm,?_⟩
 rcases hp with hp|⟨h₁,h₂,h₃⟩
 · exact crop_balance hp h
 simp only[hotC,decide_eq_true_eq] at hc
 refine⟨le_rfl,?_⟩
 rw[DoubleCut.amount,←Hinge.bill_eq (by omega)]
 exact Hinge.balanced hc.1 le_rfl h₂ h₁ h₃ h.2
def bulkTest(b u a w z p t₀ r₀ m j δ:ℕ):Bool:=
 if w≤z then
  decide (w≤a∧w-u≤a-b∧w≤2*p+1∧w-u≤2*(p-r₀)+1∧w-u≤z-t₀ ∧
   costFast a w m≤δ+costFast (a-b) (w-u) (m-j))
 else if w≤2*p+1 then
  decide (w-u≤2*(p-r₀)+1) && Trim.testStepAt t₀ a w z b u m 0 δ j
 else if t₀=2∧u=6 then
  decide (t₀=2∧u=6∧3*z≤w∧3*(z-2)≤w-6) && Hinge.approved a w z p b r₀ m δ j
 else decide (3*z≤w∧3*(z-t₀)≤w-u) && Hinge.pairApproved a w z p b u t₀ r₀ m δ j
theorem bulkTest_sound(hh:bulkTest b u a w z p t₀ r₀ m j δ=true):
  bulk a w z p m≤δ+bulk (a-b) (w-u) (z-t₀) (p-r₀) (m-j):=by
 unfold bulkTest at hh
 split at hh
 next hz=>
  rw[decide_eq_true_eq] at hh
  obtain⟨ha,ht,hp,hq,hk,he⟩:=hh
  rw[full_bulk hp hz,full_bulk hq hk,cost_fast ha,cost_fast ht]
  exact he
 split at hh
 next hp=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain⟨hr,hh⟩:=hh
  rw[wide_bulk hp,wide_bulk hr]
  simpa only[zero_mul,Nat.sub_zero,zero_add,one_mul] using Trim.checked_stepAt hh
 split at hh
 · rw[Bool.and_eq_true,decide_eq_true_eq] at hh
   obtain⟨⟨rfl,rfl,hz,hk⟩,hh⟩:=hh
   rw[bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
   exact Hinge.approved_le hh
 rw[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hz,hk⟩,hh⟩:=hh
 rw[bulk,bulk,←Hinge.bill_eq hz,←Hinge.bill_eq hk]
 exact Hinge.pairApproved_le hh
end Aster71.Bevel
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section BevelCouple
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{Y₀ Y₁ X₀ X₁:ℕ}
theorem delta_change{x y d:ℕ}(h:x≤y+d):
  na1U x≤na1U y+((d+2)/3+1):=by
 unfold na1U
 by_cases h₁:y≤x
 · omega
 omega
def extra(Y₀ X₀ d:ℕ):=
 ((X₀/2+1)*(X₀/2+2)/2)*((X₀+1)*(Y₀/2+1))*((d+2)/3+1)
/-- Compare the capped tails pointwise on the residual board. Only the entries
stamped by a point in the small triangle can contribute to the error. -/
theorem compare_delta{a' w' z' m':ℕ}(hc:Y₁≤Y₀)(hz:Y₀≤2*z)
  (h₁:m'+w'+a+4*z≤ m+w+a'+4*z'+d)(h₂:m'+w'+Y₁≤a'+4*z'+X₀):
  surplus a' w' z' Y₁ m'≤ surplus a w z Y₀ m+extra Y₀ X₀ d:=by
 let S:=activeCorner a' w' z' Y₁ m'
 have hm:S⊆pocket Y₀:=(filter_subset ..).trans (pocket_mono hc)
 have ha:surplus a' w' z' Y₁ m'= ∑v∈S,na1U (corner a' w' z' m' v):=by
  refine(sum_subset (filter_subset ..) ?_).symm
  intro v hv hn
  have hn':corner a' w' z' m' v=0:=
   Nat.eq_zero_of_not_pos fun ht=>hn (mem_filter.mpr ⟨hv,ht⟩)
  rw[hn']
  decide
 rw[ha]
 have hd (v:Quad) (hv:v∈S):corner a' w' z' m' v≤corner a w z m v+d:=by
  rcases v with ⟨i,j,t,r⟩
  have:=mem_pocket.mp (hm hv)
  simp only[corner,height]
  omega
 have he:=sum_le_sum (fun v hv=>delta_change (hd v hv))
 rw[sum_add_distrib,sum_const,smul_eq_mul] at he
 refine he.trans (Nat.add_le_add (sum_le_sum_of_subset hm) (Nat.mul_le_mul_right _ ?_))
 have ht:=active_bound h₂
 exact ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
theorem compare_bill{a' w' z' m' p':ℕ}(hc:Y₁≤Y₀)
  (h:Fits a w z p Y₀ m)(h':Fits a' w' z' p' Y₁ m')
  (h₁:m'+w'+a+4*z≤ m+w+a'+4*z'+d)(h₂:m'+w'+Y₁≤a'+4*z'+X₀)
  (hr:(∑x∈Hinge.pool a w z p,Hinge.charge w z p m x)+baseLine a' w' Y₁ m' +
     extra Y₀ X₀ d ≤
   (∑x∈Hinge.pool a' w' z' p',Hinge.charge w' z' p' m' x)+baseLine a w Y₀ m+r):
  bill a w z p (a+w-Y₀) m≤bill a' w' z' p' (a'+w'-Y₁) m'+r:=by
 have ht:=compare_delta hc h.third h₁ h₂
 rw[charge_sum h,charge_sum h',split_gain,split_gain] at hr
 omega
end Aster71.Bevel
end
end
end BevelCouple
section BevelBill
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable{L₀ L₁ t₀ δ Y₀ Y₁ X₀:ℕ}
theorem bill_full(h:a+w≤L₀)(z p m:ℕ):
  bill a w z p L₀ m=bulk a w z p m:=by
 have ht:tiles a w z p L₀=Hinge.pool a w z p:=by
  ext x
  rw[tile,Hinge.inside,ord_eq]
  omega
 rw[bill,ht,bulk]
 symm
 refine sum_congr rfl fun x hx=> ?_
 obtain⟨ha,hw,_⟩:=Hinge.inside.mp hx
 have hh:=deg_eq x
 rw[ord_eq] at hw
 by_cases ho:offset L₀ x.degree=0
 · simp only[charge,Hinge.charge,ho,Nat.sub_zero]
 unfold offset at ho
 let t:=offset L₀ x.degree
 let v:=w-(x 1+2*x 2+3*x 3)
 have hv:v≤x 0-t:=by unfold v t offset;omega
 rw[Hinge.charge,charge]
 dsimp only[Tickets.Joint.fee,Tickets.Joint.saved]
 rw[gain_tall (show v≤x 0 by omega),gain_tall hv]
 generalize Tickets.pairedGain v (x 1) (x 2) v (z-x 3) (p-(x 2+x 3))=g
 have ha':t≤x 0:=by unfold t offset;omega
 change m-(x 0+_)=m-t-(x 0-t+_)
 omega
def checksFit(a w z p Y₀ m:ℕ):=decide (
  2*w≤a∧2*Y₀≤w∧Y₀≤2*z∧Y₀≤p ∧
  m+Y₀≤a∧m+w+3*Y₀≤a+4*p∧m+w+Y₀≤a+2*(z+p))
theorem fit_sound(h:checksFit a w z p Y₀ m=true):Fits a w z p Y₀ m:=by
 simp only[checksFit,decide_eq_true_eq] at h
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:=h
 exact⟨⟨by omega,h₂,h₃,h₄⟩,h₅,h₆,h₇⟩
theorem Fits.lower(h:Fits a w z p Y₀ m)(hn:n≤ m):
  Fits a w z p Y₀ n:=by
 have h₁:=h.first
 have h₂:=h.second
 have h₃:=h.last
 exact⟨h.toFit,by omega,by omega,by omega⟩
def shock(a w z Y₀ m a' w' z' Y₁ m':ℕ):=
 extra Y₀ (m'+w'+Y₁-(a'+4*z')) (m'+w'+a+4*z-(m+w+a'+4*z'))
def rebateTest(b u a w z p t₀ r₀ Y₀ Y₁ m j δ:ℕ):=
 let out:=fastLine (a-b) (w-u) Y₁ (m-j)+shock a w z Y₀ m (a-b) (w-u) (z-t₀) Y₁ (m-j)
 let income:=fastLine a w Y₀ m+δ
 decide (out≤ income) && bulkTest b u a w z p t₀ r₀ m j (income-out)
theorem rebate_sound(hc:Y₁≤Y₀)(h:Fits a w z p Y₀ m)
  (h':Fits (a-b) (w-u) (z-t₀) (p-r₀) Y₁ (m-j))
  (he:rebateTest b u a w z p t₀ r₀ Y₀ Y₁ m j δ=true):
  bill a w z p (a+w-Y₀) m ≤
  δ+bill (a-b) (w-u) (z-t₀) (p-r₀) (a-b+(w-u)-Y₁) (m-j):=by
 simp only[rebateTest,Bool.and_eq_true,decide_eq_true_eq,fastLine_eq] at he
 have hb:=bulkTest_sound he.2
 rw[add_comm δ]
 refine compare_bill (d:=m-j+(w-u)+a+4*z-(m+w+(a-b)+4*(z-t₀)))
  (X₀:=m-j+(w-u)+Y₁-(a-b+4*(z-t₀))) hc h h' (by omega) (by omega) ?_
 unfold bulk at hb
 unfold shock at he hb
 omega
end Aster71.Bevel
end
end
end BevelBill
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section BevelMeter
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀:ℕ}
def meterTestB (b u a w z p L₀ t₀ r₀ L₁ m e δ:ℕ):=
 decide (b≤a∧u≤w∧t₀≤z∧r₀≤p∧L₁≤L₀) &&
 hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
 (if a+w≤L₀ then
   decide (a-b+(w-u)≤L₀-L₁) &&
   Tests.check (fun j=>bulkTest b u a w z p t₀ r₀ (m-e*j) j δ) (b+u+1)
  else
   let y:=a+w-L₀
   let v:=a-b+(w-u)-(L₀-L₁)
   decide (L₀-L₁≤a-b+(w-u)∧v≤y) &&
   checksFit a w z p y m && checksFit (a-b) (w-u) (z-t₀) (p-r₀) v m &&
   Tests.check (fun j=>rebateTest b u a w z p t₀ r₀ y v (m-e*j) j δ) (b+u+1))
theorem meter_soundB (h:meterTestB b u a w z p L₀ t₀ r₀ L₁ m e δ=true):
  MeterC b u a w z p L₀ t₀ r₀ L₁ m e δ:=by
 unfold meterTestB at h
 rw[Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hw,hz,hp,hL⟩,ht⟩,h⟩:=h
 refine⟨ha,hw,hz,hp,hL,hotTest_sound ht,fun j hj=> ?_⟩
 refine⟨L₀,le_rfl,?_⟩
 rw[Nat.add_mul,one_mul,Nat.sub_add_eq]
 split at h
 next h₀=>
  rw[Bool.and_eq_true,decide_eq_true_eq] at h
  rw[bill_full h₀,bill_full h.1]
  have hv:=Tests.checked h.2 (Nat.lt_succ_of_le hj)
  exact bulkTest_sound hv
 next h₀=>
  simp only[Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨⟨hv,hy⟩,h₁⟩,h₂⟩,h⟩:=h
  have he:=Tests.checked h (Nat.lt_succ_of_le hj)
  have hh:=rebate_sound (δ:=δ) (j:=j) hy ((fit_sound h₁).lower (Nat.sub_le m (e*j)))
   ((fit_sound h₂).lower ((Nat.sub_le _ _).trans (Nat.sub_le m (e*j))))
   he
  rwa[Nat.sub_sub_self (le_of_not_ge h₀),Nat.sub_sub_self hv] at hh
/-- Use a separate slope for every contact order when no individual
coordinate or pair cutoff is active. -/
def ticketMeter (b u a w z p L₀ t₀ r₀ L₁ m e δ:ℕ):=
 if L₀<a+w∧z=w∧p=w∧t₀=u∧r₀=u then
  Flat.meter b u a w (a+w-L₀) L₁ m e δ
 else meterTestB b u a w z p L₀ t₀ r₀ L₁ m e δ
theorem ticketMeter_sound (h:ticketMeter b u a w z p L₀ t₀ r₀ L₁ m e δ=true):
  MeterC b u a w z p L₀ t₀ r₀ L₁ m e δ:=by
 unfold ticketMeter at h
 split at h
 next h₀=>
  obtain⟨hl,hz,hp,ht,hr⟩:=h₀
  subst z p t₀ r₀
  simp only[Flat.meter,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hb,hu,hL⟩,ht⟩,hs⟩:=h
  rw[Nat.sub_sub_self hl.le] at hL
  refine⟨hb,hu,hu,hu,hL,Flat.hotTest_sound ht,fun j hj=> ?_⟩
  have hh:=Flat.checked hs (Nat.lt_succ_of_le hj)
  simp only[Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain⟨⟨hz,hx,hy⟩,hc⟩:=hh
  let localY:=Flat.localTrim b u a w (a+w-L₀) (m-e*j)
  have hY:localY≤a+w-L₀:=min_le_left ..
  have hZ:b+u≤L₁+localY:=hz
  refine⟨a+w-localY,by omega,?_⟩
  have hq:=Flat.step_sound (Flat.plain_of hx) (Flat.plain_of hy) hc
  rw[Nat.succ_mul,←Nat.sub_sub,show a+w-localY-L₁=a-b+(w-u)-(localY+L₁-(b+u)) by omega]
  exact hq
 next=>exact meter_soundB h
end Aster71.Bevel
end
end
end BevelMeter
section BevelCorner
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {K₀:Type} [Field K₀] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form K₀} {x y:Shape} {α β:K₀}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial K₀)
local notation "xx" => MvPolynomial.X (R:=Polynomial K₀) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀:ℕ}
open Banner
variable {k i' h' k':ℕ}
def GoodB (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c<creditC l a w z q₀ L₀ t₀ r₀ L₁ b u n L h
theorem GoodB.linear (hp:0<p+q)
  (hj:OnLine p q i j k) (hh:OnLine p q i' h' k')
  (hi:allowed (131071+i') i m e) (hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i i') (h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c k k'):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
  (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
  (OnLine.fixed p q (262144*δ))).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (Bevel.poles a w z q₀ L₀))
 have hs:=(((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁
theorem GoodB.trapezoid (hs:allowed 131071 j m e)
  (hi:i=131071*b∨131994*b≤ i) (hj:max i (131994*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0) (h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (131994*b)) 923)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0) (h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 923)
  (hh:h≤923) (hl:i≤L) (hr:L≤j) (hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights (Nat.zero_le _) hh
 have hh₀:=(max_le hl hd)
 have hx:=allowed_page hs (hh₀.trans hr) hh
 have hy:=allowed_page hs le_rfl hh
 have hA:=GoodB.linear hp (page_line hh hq hi) hq
  (allowed_page hs (hl.trans hr) (by decide)) hx
  (allowed_page hs hj le_rfl) h₀ h₁
 have hB:=GoodB.linear hp (OnLine.fixed p q j) hq
  (allowed_page hs le_rfl (by decide)) hy
  (allowed_page hs le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact GoodB.linear hp hr' (OnLine.fixed r s h) hx (allowed_page hs hr hh) hy hA hB
def cornerB (b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree a w z q₀ L₀+h*valueDepth a w z q₀ L₀+262144*δ+c)
  +h*valuePoles a w z q₀ L₀ <
  (l+1)*(n*valueCount a w z q₀ L₀+L*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
   h*valueDepth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*valuePoles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
theorem corner_soundB (ha:Model a w z q₀) (ht:Model (a-b) (w-u) (z-t₀) (q₀-r₀))
  (h₁:Fit a w z q₀ (a+w-L₀))
  (h₂:Fit (a-b) (w-u) (z-t₀) (q₀-r₀) (a-b+(w-u)-(L₀-L₁)))
  (hc:cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h=true):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 unfold GoodB
 dsimp only[debitC,creditC]
 rw[←valueCount_eq h₁ ha,←valueCount_eq h₂ ht,←valueDegree_eq h₁ ha,
  ←valueDegree_eq h₂ ht,←valueDepth_eq h₁ ha,←valueDepth_eq h₂ ht,
  ←valuePoles_eq h₁ ha,←valuePoles_eq h₂ ht]
 exact of_decide_eq_true hc
end Aster71.Bevel
end
end
end BevelCorner
section BevelFund
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ localY₀₀ localY₀₁ X₀:ℕ}
open Banner
variable {g g₀ g₁:ℕ}
def ready (a w z p L:ℕ):=
 modelTest a w z p && checksFit a w z p (a+w-L) 0
theorem ready_sound (hh:ready a w z p L=true):
  Model a w z p∧Fit a w z p (a+w-L):=by
 rw[ready,Bool.and_eq_true] at hh
 exact⟨modelTest_sound hh.1,(fit_sound hh.2).toFit⟩
structure Ticket where
 depth:ℕ
 scale:ℕ
 top:ℕ
 charge:ℕ
 trim:ℕ
def Ticket.check (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i:ℕ) (x:Ticket):=
 let L₀:=a+w-x.trim
 let L₁:=b+g₁
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁∧(g₀=g₁∨a-b+(w-u)≤L₀-L₁)) &&
 ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
 decide (d≤e∧(i=131071*b∨131994*b≤ i)∧max i (131994*b)≤j ∧
  e*(j+178286-131071)+j+131071*(a-b)≤m*178286) &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (131994*b)) 923 &&
  cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 923 &&
  ticketMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
def FundsB (b u a w z q₀ t₀ r₀ l d c g L h:ℕ):=
 ∃L₀ L₁ m e δ,b+g≤L₁∧(b+g=L₁∨a-b+(w-u)≤L₀-L₁)∧d≤e ∧
  allowed (131071+h) L m e∧Funded b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c
theorem Ticket.sound (x:Ticket) (hg:g₀≤g) (hg':g≤g₁)
  (hx:x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
  (hh:h≤923) (hl:i≤L) (hr:L≤x.top) (hd:(131071+h)*b≤L):
  FundsB b u a w z q₀ t₀ r₀ l d c g L h:=by
 rcases x with ⟨m,e,j,δ,localY₀⟩
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 obtain⟨hL,hL₀,hL₁,hg₁⟩:=ht
 change L≤j at hr
 have ha:allowed 131071 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-131071 by omega)
  unfold limitAt
  omega
 exact⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
  (fun h=>congrArg (b+·) (by omega:g=g₁)),he,allowed_page ha hr hh,
  ticketMeter_sound hm,hL,hL₀,hL₁,hw,
  GoodB.trapezoid ha hi hj (corner_soundB hM hN hF hG h₀)
   (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
   (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩
end Aster71.Bevel
end
end
end BevelFund
section BevelCoverage
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k:Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
 {F G H Q R:Form k} {x y:Shape} {α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
open Swell Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀:ℕ}
variable {g₀ g₁ g₂ i':ℕ}
def Coverage (b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:ℕ):=
 ∀h L g,h≤923→(131071+h)*b≤L→i≤L→ L<j→ g₀≤g→ g≤g₁ →
  FundsB b u a w z q₀ t₀ r₀ l d c g L h
def pack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j:ℕ):ℕ→ List Ticket→Bool
 | i,[]=>decide (j≤ i)
 | i,x::xs=>x.check b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
   pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs
theorem agree {xs:List Ticket}
  (hx:pack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true):
  Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁:=by
 induction xs generalizing i with
 | nil=>
  rw[pack,decide_eq_true_eq] at hx
  intro h L g hh hd hl hr hg hk
  omega
 | cons x xs ih=>
  rw[pack,Bool.and_eq_true] at hx
  intro h L g hh hd hl hr hg hk
  by_cases he:L≤x.top
  · exact x.sound hg hk hx.1 hh hl he hd
  exact ih hx.2 h L g hh hd (by omega) hr hg hk
theorem Coverage.join (h₀:Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁):
  Coverage b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁:=by
 intro h L g hh hd hl hr hg hk
 rcases lt_or_ge L j with he|he
 · exact h₀ h L g hh hd hl he hg hk
 exact h₁ h L g hh hd he hr hg hk
theorem Coverage.stack (h₀:Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
  (h₁:Coverage b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂):
  Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₂:=by
 intro h L g hh hd hl hr hg hk
 rcases le_or_gt g g₁ with he|he
 · exact h₀ h L g hh hd hl hr hg he
 exact h₁ h L g hh hd hl hr he hk
def MapReady (b u a w z q₀ t₀ r₀ l d c:ℕ):=
 Coverage b u a w z q₀ t₀ r₀ l d c (131071*b) ((b+u)*178286+1) 0 u
theorem choose_funds (hm:MapReady b u a w z q₀ t₀ r₀ l d c)
  (hh:h≤923) (hd:(131071+h)*b≤L) (hr:L≤(b+u)*178286) (H:Form k)
  (hb:H.totalDegree=b) (hu:Raw.index H=u):
  ∃L₀ L₁ m e δ,topSlope H≤L₁∧(topSlope H=L₁∨a-b+(w-u)≤L₀-L₁)∧d≤e ∧
   allowed (131071+h) L m e∧Funded b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:=by
 have⟨hs,ht⟩:=slope_range H
 rw[hb] at hs
 rw[hb,hu] at ht
 have hx:=hm h L (topSlope H-b) hh hd ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd)
  (Nat.lt_succ_of_le hr) (Nat.zero_le _) (by omega)
 rwa[FundsB,Nat.add_sub_of_le hs] at hx
end Aster71.Bevel
end
end
end BevelCoverage
end
section
set_option linter.all false
set_option Elab.async false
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
theorem last_capLin(hp:h∈Banner.roofLin φ l a b (n+1)):
  cloud E h≤sheet φ Banner.scaleLin Banner.scaleLin n n:=by
 refine cloud_le.mpr fun i=> ?_
 obtain⟨P,hP,he⟩:=(Banner.mem_palette.mp hp).2 i
 have hv:WeightCap Banner.scaleLin n P:=fun x hx=>
  Nat.le_of_lt_succ (Banner.strip_memLin.mp (Banner.tail_memLin.mp hP x hx)).2.2
 exact⟨P,hv,hv,he⟩
theorem mixed_widthLin(hn:pderiv 2 (pderiv 3 H)≠0):3≤Banner.widthLin H:=by
 have hi:=mem_vars_iff_degreeOf_ne_zero.mpr (degree_if_partial hn)
 obtain⟨ν,hν,h⟩:=(mem_vars_iff_mem_support 2).mp hi
 have hh:ν+Finsupp.single 3 1∈H.support:=by
  rw[MvPolynomial.mem_support_iff] at hν ⊢
  rw[coeff_pderiv] at hν
  exact left_ne_zero_of_mul hν
 have ht:Banner.tailLin (ν+Finsupp.single 3 1)≤Banner.widthLin H:=
  Koala73.Loom.highest Banner.scaleLin H _ hh
 rw[Banner.tail_eqLin] at ht
 simp[Finsupp.single_apply] at ht
 have:=Finsupp.mem_support_iff.mp h
 omega
theorem bend_full(hr:h∈Banner.roofLin φ r a b (n+1)):
  h∈Banner.roof φ r a b (b+1):=by
 refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hr
 intro F hF
 refine Banner.tail_mem.mpr fun x hx=> ?_
 obtain⟨h1,h2,_⟩:=Banner.strip_memLin.mp (Banner.tail_memLin.mp hF x hx)
 refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
 rw[Banner.tail_eq]
 rw[Contact.ord_eq] at h2
 omega
theorem guardLin[CharP Φ p](hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<p)(ht:H.totalDegree*a<p)
  (hm:Multiplicity φ δ l)(hu:Banner.widthLin H*n<2*l*(k+1))
  (hh:h≠0)(hr:h∈Banner.roofLin φ r a b (n+1)):Guarded E δ h k:=by
 intro f hf he hk i
 have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
 refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf (bend_full hr) i) (copies_pos hf) ht ?_ hz
 by_contra hx
 obtain⟨u,hi⟩:=hm _ hz hx
 have hc:Cut φ 2 Banner.scaleLin (Banner.widthLin H):=
  make_cut (by decide) (by decide) (by decide) (Koala73.Loom.cap_equiv.mp le_rfl)
   ((hp H).mpr (dvd_refl _)) hn
 have hw:=hc.width_bound hφ (ribbon_factor hφ hh hf (last_capLin hr) i) (trans_block hx hi)
 change l*copies h f*(1*2)≤_ at hw
 rw[show l*copies h f*(1*2)=2*l*copies h f by ring] at hw
 exact hu.not_ge ((Nat.mul_le_mul_left (2*l) hk).trans hw)
end Aster71.Plane
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E F:Type} [Field E][Field F]{d:Derivation ℤ E E}
 {φ:MvPolynomial Coord E →+* F}{δ:Derivation ℤ F F}{M:Motion E Coord}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
open Aster71.Clipped
theorem kept3(h:WeightCap tag 0 Q):active Q 2:=by
 have he:tag=mask 2:=by funext j;fin_cases j<;>rfl
 rw[he] at h
 exact kept_iff.mp h
theorem linear_constant(h:WeightCap tag 1 Q)(hd:pderiv 3 Q=0):active Q 2:=by
 intro i hi
 by_contra hn
 have h₃:i=3:=by fin_cases i<;>first | rfl | contradiction
 subst i
 obtain⟨x,hx,hx'⟩:=coord_term hi
 obtain⟨y,rfl⟩:=lower_term hx'
 have he:=h _ hx
 rw[tag_eq,Finsupp.add_apply,Finsupp.single_eq_same] at he
 have ht:y 3=0:=by omega
 apply mem_support_iff.mp hx
 have hc:=congrArg (fun f:MvPolynomial Coord E=>f.coeff y) hd
 simp[coeff_pderiv,ht] at hc
 exact hc
theorem split_linear(h:endWeight Q≤1):
  active (pderiv 3 Q) 2∧active (Q-pderiv 3 Q*MvPolynomial.X 3) 2:=by
 have hQ:WeightCap tag 1 Q:=Finset.sup_le_iff.mp h
 have hA:WeightCap tag 0 (pderiv 3 Q):=hQ.pd 3
 have ha:=kept3 hA
 refine⟨ha,linear_constant (hQ.sub (hA.mul (WeightCap.var 3))) ?_⟩
 rw[map_sub,pderiv_mul,ha.silent (by decide)]
 simp
theorem graph_decompC(h:Law Q 3 b (v+2))(hv:0<v)(ht:endWeight Q≤1)(hm:pderiv 2 (pderiv 3 Q)=0)
  (hs:v≤ s)(hb:b≤ s+1):
  ∃G:Graph E,G.law=Q∧G.Bounded s v:=by
 let A:=pderiv 3 Q
 let C₀:=Q-A*MvPolynomial.X 3
 have hi:WeightCap Fin.val (v-1) A:=by
  have h':=h.index.pd 3
  change WeightCap Fin.val (v+2-3) A at h'
  exact h'.mono (by omega)
 have hA:active A 2:=(split_linear ht).1
 have hA':active (pderiv 2 A) 0:=by
  unfold A
  rw[hm]
  exact kept_iff.mp WeightCap.zero
 have he:WeightCap Fin.val (v+2) C₀:=
  h.index.sub ((hi.mul (WeightCap.var 3)).mono (show v-1+3≤v+2 by omega))
 have hd:active C₀ 2:=(split_linear ht).2
 have ho:A.totalDegree≤ s:=
  total_of_cap (((WeightCap.of_total h.ordinary).pd 3).mono (show b-1≤ s by omega))
 have hc:C₀.totalDegree≤ s+1:=
  total_of_cap (((WeightCap.of_total h.ordinary).mono hb).sub
   ((WeightCap.of_total ho).mul (WeightCap.var 3)))
 let G:Graph E:=⟨A,C₀,hA,hd,hA'⟩
 exact⟨G,add_sub_cancel _ _,hv,hs,ho,hc,hi,he⟩
end Aster71
end
end
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace Census.Model
open MvPolynomial
variable{a₀ c₀:ℚ}
theorem graph_countC[CharP E 2130706433]
  (hm:Model B₀ R y (v₀+2))
  (hp:PhysicalBase k d ι n)
  (hj:JetData f ι (ν Polynomial.X) d j₀ T 3 n)
  (hr:r.Valid b.d)(hsc:B₀.Scene R T j₀ (fun _=>1) a₀ c₀)
  (hs:s≤17)(hv:0<v₀)(hv':v₀≤4)(ht:Clipped.endWeight R≤1)(hmix:pderiv 2 (pderiv 3 R)=0)(hy:y≤ s+1)(hw:v₀≤ s)
  (hd:pderiv 3 R≠0)(hshort:ShortEq k R)
  (h₁:firstCost s v₀≤e):
  (T.card:ℚ)≤569250000000000*e+a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)):=by
 obtain⟨G,rfl,hb⟩:=graph_decompC hm.law hv ht hmix hw hy
 let p:=fun z=>eval (j₀ z) (pderiv 3 G.law)=0
 have hh:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.law=0:=by
  intro z hz
  simpa only[thick_one,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
 have ha:∀z∈T.filter (fun z=> ¬p z),eval (j₀ z) G.A≠0:=by
  intro z hz
  rw[←G.pd_law]
  exact(mem_filter.mp hz).2
 have hh':G.a≠0→3≤v₀→secondCost s v₀≤e:=by
  rw[G.pd_law] at hmix
  exact fun h _=>(h hmix).elim
 have hg:=Graph.regular_count hp (hj.sub (filter_subset _ _) le_rfl)
  hr hb (hs.trans (by decide)) hv' hh ha hshort h₁ hh'
 have hc:=hm.derivative_bound hsc hd
 rw[←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
 exact add_le_add hg hc
end Census.Model
end Aster71
end
section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
local notation "ν" => algebraMap (Polynomial k) E
namespace Full
variable(h:Full f y H b u T)
include h
theorem graph_countC(g:Concrete k f y)(hF:ShortEq k H)(hu:u=v+2)
  (hs:m≤17)(hv:0<v)(hv':v≤4)(ht:Clipped.endWeight H≤1)(hmix:pderiv 2 (pderiv 3 H)=0)(hy:b≤ m+1)(hw:v≤ m)
  (h₁:firstCost m v≤A):
  (T.card:ℚ)≤569250000000000*A+discard b u:=by
 subst u
 obtain⟨B,l,hg⟩:=origin_gauge h.low h.small
 rw[discard,←hg.convert]
 exact(h.model hg.toRoom).graph_countC g.properties (g.jets_at h.inside)
  g.rates (h.unit g.toSetup hg) hs hv hv' ht hmix hy hw h.derivative hF h₁
end Full
end Aster71.Layers
namespace Aster71.Tests
open Layers Raw Census
theorem sixth_cost{b:ℕ}(hl:2≤b)(hu:b≤15):
  569250000000000*firstCost (↑(max 4 (b-1):ℕ)) 4+discard b 6≤ income b 6:=by
 have h:569250000000000*180*(6*(max 4 (b-1))*4^2)+fee b 6 b 6 ≤
   720*income b 6+569250000000000*180*(3*4^3):=by
  interval_cases b<;>decide+kernel
 have hh:=graph_cleared h
 push_cast at hh
 unfold firstCost
 norm_num
 exact hh
end Aster71.Tests
end
section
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
variable{G:Graph E}
theorem linear_axis(hp:Banner.principal φ H)(ht:Clipped.endWeight H≤1)
  (hn:φ (pderiv 3 H)≠0):axis φ 3∈roofField φ:=by
 have hh:=(hp H).mpr (dvd_refl _)
 have he:axis φ 3= -φ (H-pderiv 3 H*MvPolynomial.X 3)/φ (pderiv 3 H):=by
  rw[eq_div_iff hn,axis,map_sub,map_mul,hh,zero_sub,neg_neg,mul_comm]
 rw[he]
 exact div_mem (neg_mem (floor_le (floor_active φ (split_linear ht).2)))
  (floor_le (floor_active φ (split_linear ht).1))
theorem linear_all(hp:Banner.principal φ H)(htop:Clipped.endWeight H≤1)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(z:Φ):z∈roofField φ:=by
 have hi (i:Coord):axis φ i∈roofField φ:=by
  by_cases h:i=3
  · subst i
    exact linear_axis hp htop hn
  exact floor_le (floor_axis φ (by omega))
 have hv (P:MvPolynomial Coord E):φ P∈roofField φ:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact floor_le (floor_active φ (kept_iff.mp (WeightCap.const _)))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (hi i)
 obtain⟨P,Q,hq,he⟩:=hφ z
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
theorem linear_multiplicity(hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 H)≠0)(hd:Follows φ H d₀ δ)(htop:Clipped.endWeight H≤1)
  (hm:pderiv 2 (pderiv 3 H)≠0):Multiplicity φ δ 2:=by
 obtain⟨D,hD,hf⟩:=has_flow hd hn
 have hx:Transcendental (base φ 2) (axis φ 2):=axis_trans (independent hp hn) 2
 refine double (fun z hz ht h=> ?_)
 have hh:=polynomial_motion hx ht h (linear_all hp htop hφ hn z) hD.polynomial (hf z hz)
 rw[hD.next 2 (by decide)] at hh
 exact proper_pole hp hm hh
end Aster71.Plane
end
end
end
end
section
-- SixSurface
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! For a linear highest derivative, one separant is sufficient for the full implicit motion. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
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
theorem linearSixCurve(hj:JetData family ξ u₀ d₀ J I₀ 3 n)(hm:Law H 3 b 6)
  (htop:Clipped.endWeight H≤1)
  (hs:Speeds B₁ l s 4)(hb:b-1≤s)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)(hr:r₁.Valid basis.d)
  (hn:2*r₁.beta≤n)(hl:l≤r₁.c):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((r₁.c:ℚ)/l):=by
 have hv:active (pderiv 3 H) 2:=(split_linear htop).1
 have hx:=fun z hz=>simple_regular (hj.aligned z hz) (hh z hz) (he z hz) (hv.silent (by decide))
 have h₁:(simple H d₀).Small B₁.S s:=by
  rw[hs.first]
  exact simple_small (WeightCap.of_total hm.ordinary) (after_one 3) hb hs.ordinary
 have h₂:(simple H d₀).Small B₁.T 4:=by
  rw[hs.second]
  exact simple_small hm.index (after_index 3) (by decide) (by decide)
 have hc:=(simple H d₀).onCurve hx hj.init hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 refine hc.all hr hn hl ?_
 simpa only[Motion.flow,simple,eval_X] using hj.values
end Aster71.Coast
end
end
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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
theorem linearSixSurface(hm:Model B₁ H b 6)
  (htop:Clipped.endWeight H≤1)(g:Concrete k₀ family J)
  (hx:Tile B₁ s 4)(hb:b-1≤s)
  (ht:I₀⊆family.labels)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 (117717/(6:ℚ)) ∧
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 2 (117717^2/(6:ℚ)^2):=by
 have h₁:=g.rates.bounds.2.2.2.1
 have h₂:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=Coast.linearSixCurve (g.jets.sub ht (le_refl 3)) hm.law htop hx.speed hb hh he g.rates
  (by omega) (by omega)
 have hy:(g.rate.c:ℚ)+1≤117717:=by exact_mod_cast g.rates.bounds.2.2.2.2.1
 have hy':(g.rate.c:ℚ)≤117717:=by linarith
 constructor
 · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
 refine(hc.surface (by omega) hx.speed.pos).mono ?_
 rw[div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[pow_two]
 exact mul_le_mul hy' hy (by positivity) (by positivity)
end Aster71.Swell
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open Coast
theorem simple_global(h:pderiv 3 (pderiv 3 R)=0)(d:Derivation ℤ E E):
  Normal d (simple R d):=by
 change Implicit.delta d (after 3) R 3 (pderiv 3 R)=pderiv 3 R*dr d 1 (after 3) (pderiv 3 R)
 rw[Implicit.delta_formula,h,mul_zero,sub_zero]
theorem simple_parallel(d:Derivation ℤ E E)(R:MvPolynomial Coord E)
  (I:Ideal (MvPolynomial Coord E)):Parallel d I (simple R d) (scalarMotion d R):=by
 intro F
 rw[sub_eq_zero.mpr (show _=_ from ?_)]
 · exact I.zero_mem
 simp only[simple,scalarMotion,Implicit.motion,Motion.differential,dr_apply,mul_sum,mul_add,mul_assoc]
structure Sleek(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:Rate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₂:(scalarMotion d Q).Small B.T 7
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).check d basis ι u n r.x∈P
variable{P₀:Ideal (MvPolynomial Coord E)}{j:K→ Coord→E}{basis:f.Basis}{v₂:ℕ}{B₁:Box Coord}
 {U:MvPolynomial Coord E}
theorem Sleek.reconstruct(h:Sleek P₀ T basis ι u d j n r B₁ l s v₂ U)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.surface):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P₀=RingHom.ker φ ∧
   Nonempty (Reconstruction φ basis ι u (scalarMotion d U) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P₀ h.heavy.prime
 have hD:φ (scalarMotion d U).D≠0:=by
  have h₀:φ (pderiv 3 U)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.surface:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
theorem simple_scale_price(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49584≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  60000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49584:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(540000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*49584*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=540000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem Sleek.closed(h:Sleek D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:4≤v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*7*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) Dp h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq Dp he hu
  (b:=60000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hx:(4:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith)
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply simple_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end Aster71
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open Coast
variable{steps extra price:ℕ}
theorem reserveSimple(hr:r.Valid b.d)(hb:b₀≤28)(hs:s≤54):
  ∃extra steps,ReserveFresh r b.d b₀ s (freshRate b₀ s) extra steps ∧
   63000≤r.surface+extra:=by
 obtain⟨extra,steps,h⟩:=reserve_fresh hr hb hs
 by_cases hh:63000≤r.surface+extra
 · exact⟨extra,steps,h,hh⟩
 have hc:r.c+1≤117717:=hr.bounds.2.2.2.2.1
 have he:r.surface+(63000-r.surface)=63000:=by omega
 refine⟨63000-r.surface,steps,⟨?_,?_,h.size,h.positive,h.tangent⟩,he.ge⟩
 · rw[he]
   exact(Nat.mul_le_mul_right _ hc).trans ((by decide:117717*63000≤88008^2).trans (Nat.pow_le_pow_left (freshRate_floor _ _) 2))
 · exact h.room.trans (Nat.mul_le_mul_left _ (by omega))
theorem Heavy.simpleFresh[CharP E 2130706433]
  (spec:ReserveFresh r b.d b₀ s price extra steps)
  (h:Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j₀ T 3 n)
  (hm:∀z∈T,(simple R d).Regular d (j₀ z))
  (hcost:63000≤r.surface+extra)
  (hs:Speeds B₀ l s v₀)(h₁:(simple R d).Small B₀.S s)
  (h₂:(simple R d).Small B₀.T v₀)
  (hv:4≤v₀)(hs':v₀≤ s)(hmax:s≤54)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤28)
  (hsep:pderiv 3 R∉D)
  (hf:(simple R d).check d b ι u n r.x∉Ideal.span {R}):
  Tangent ((simple R d).differential d) D∧(simple R d).check d b ι u n r.x∈D:=by
 let M₀:=simple R d
 let Q:=M₀.check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hw:18826<r.x:=by omega
 have he:=spec.room
 generalize hδ:(18826:ℕ)=δ₁ at hw he
 have hc:=Motion.controlled h₁ h₂ hm
 have hQ:Still (M₀.differential d) D steps Q:=h.still hfee
  (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) hc.deriv
 refine⟨?_,hQ 0 spec.positive⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.delta_Q];exact Ideal.zero_mem _)
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤83000
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤83000:=by exact_mod_cast hF'.trans hl
   have ht':Tariff B₀ s v₀ F 62250:=by
    constructor
    · rw[hs.first]
      exact(WeightCap.of_total hh).mono (by omega)
    rw[hs.second]
    exact(weight_ordinary (k:=3) (fun i=>by omega) _).mono (by omega)
   exact h.still ht' (t:=1) Dp (by omega)
    (fun z hz=>thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
 have hd:Q.totalDegree≤(37236*37236+2*37236)*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  have ha:=hr.bounds.2.2.1
  have hw':r.wt b.d≤37236*37236+2*37236:=
   (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
  exact(total_of_cap ht').trans (Nat.mul_le_mul_right _ hw')
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*83000:=by
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))
end Aster71
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open Coast
theorem JetData.simple_surface[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:60000000000000000≤T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ 6 s 4)
  (hdeg:Law R 3 b₀ 6)(htop:Clipped.endWeight R≤1)(hmax:b₀≤28)
  (hb₀:b₀-1≤ s)(hs':4≤ s)(hmax':s≤54):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((freshRate b₀ s:ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(scalarMotion d R).Small Fin.val 7:=hdeg.second Dp
 have hf:=h.ambientFresh hb hr ⟨ht,Or.inl Dp⟩ hq (hdeg.ordinary.trans hmax)
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(simple R d).Small B₀.S s:=by
  rw[hs.first]
  exact simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hb₀ hs.ordinary
 have h₂:(simple R d).Small B₀.T 4:=by
  rw[hs.second]
  exact simple_small hdeg.index (after_index 3) Dp Dp
 have h₃:pderiv 3 (pderiv 3 R)=0:=(split_linear htop).1.silent Dp
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have ht':=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hcurve:=linearSixCurve h hdeg htop hs hb₀ hv ha hr (by omega) (by omega)
 obtain⟨extra,steps,spec,hcost⟩:=reserveSimple hr hmax hmax'
 refine RateCap.mono ?_ (spec.money (l:=6))
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s 4 6 ((r.c+1:ℚ)/6) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.bounds;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hu:pderiv 3 R∉P)
   (htan:Tangent ((simple R d).differential d) P):
   (simple R d).check d b ι (ν Polynomial.X) n r.x∈P↔
   (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∈P:=
  (simple_parallel d R P).check hp le_rfl hu (hp.mul_notMem hu hu) htan
   (simple_global h₃ d) (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
 have hzero:Tangent ((simple R d).differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.delta_Q];exact Ideal.zero_mem _)
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
  (fun hx=>hsep (hD hx)) hzero).mp hf
 have hr':=fun z hz=>simple_regular (h.aligned z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
 obtain⟨htan,hsing⟩:=hH.simpleFresh spec hr (by omega) (h.sub hu (le_refl 3))
  hr' hcost hs h₁ h₂ Dp hs' hmax' hD' hq hdeg.ordinary hmax hsep haux
 have hI:Sleek D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s 4 R:=
  ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,(simple_parallel d R D).tangent hp le_rfl hsep htan,
   (hcomp _ hp hsep htan).mp hsing⟩
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper Dp Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
end Aster71
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open Coast
structure SteadyJet(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:Rate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₂:(scalarMotion d Q).Small B.T 9
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).check d basis ι u n r.x∈P
variable{P₀:Ideal (MvPolynomial Coord E)}{j:K→ Coord→E}{basis:f.Basis}{v₂:ℕ}{B₁:Box Coord}
 {U:MvPolynomial Coord E}
theorem SteadyJet.reconstruct(h:SteadyJet P₀ T basis ι u d j n r B₁ l s v₂ U)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.surface):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P₀=RingHom.ker φ ∧
   Nonempty (Reconstruction φ basis ι u (scalarMotion d U) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P₀ h.heavy.prime
 have hD:φ (scalarMotion d U).D≠0:=by
  have h₀:φ (pderiv 3 U)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.surface:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
theorem steady_scale_price(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49584≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  100000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49584:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(900000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*49584*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=900000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem SteadyJet.closed(h:SteadyJet D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:3≤v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*9*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) (by decide) h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
  (b:=100000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hx:(3:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith)
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply steady_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
end Aster71
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open Coast
variable{steps extra price:ℕ}
theorem Heavy.fiveFresh[CharP E 2130706433]
  (spec:ReserveFresh r b.d 25 48 price extra steps)
  (h:Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j₀ T 3 n)
  (hm:∀z∈T,(simple R d).Regular d (j₀ z))
  (hcost:63000≤r.surface+extra)
  (hs:Speeds B₀ l s v₀)(h₁:(simple R d).Small B₀.S s)
  (h₂:(simple R d).Small B₀.T v₀)
  (hv:3≤v₀)(hs':v₀≤ s)(hmax:s≤54)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀=15)(hsize:s=14)
  (hsep:pderiv 3 R∉D)
  (hf:(simple R d).check d b ι u n r.x∉Ideal.span {R}):
  Tangent ((simple R d).differential d) D∧(simple R d).check d b ι u n r.x∈D:=by
 let M₀:=simple R d
 let Q:=M₀.check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hw:18826<r.x:=by omega
 have he:=spec.room
 generalize hδ:(18826:ℕ)=δ₁ at hw he
 have hc:=Motion.controlled h₁ h₂ hm
 have hQ:Still (M₀.differential d) D steps Q:=h.still hfee
  (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) hc.deriv
 refine⟨?_,hQ 0 spec.positive⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.delta_Q];exact Ideal.zero_mem _)
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤62000
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) (by decide) (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤62000:=by exact_mod_cast hF'.trans hl
   have ht':Tariff B₀ s v₀ F 62250:=by
    constructor
    · rw[hs.first]
      exact(WeightCap.of_total hh).mono (by omega)
    rw[hs.second]
    exact(weight_ordinary (k:=3) (fun i=>by omega) _).mono (by omega)
   exact h.still ht' (t:=1) (by decide) (by omega)
    (fun z hz=>thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
 have hd:Q.totalDegree≤(37236*37236+2*37236)*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  have ha:=hr.bounds.2.2.1
  have hw':r.wt b.d≤37236*37236+2*37236:=
   (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
  exact(total_of_cap ht').trans (Nat.mul_le_mul_right _ hw')
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*62000:=by
  have hw:=spec.tangent
  have hp:b₀*((37236*37236+2*37236)*s)≤ steps*62000:=by
   rw[hbnd,hsize]
   omega
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans hp
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))
end Aster71
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! For a linear highest derivative, one separant is sufficient for the full implicit motion. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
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
theorem linearFiveCurve(hj:JetData family ξ u₀ d₀ J I₀ 3 n)(hm:Law H 3 b 5)
  (htop:Clipped.endWeight H≤1)
  (hs:Speeds B₁ l s 3)(hb:b-1≤s)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)(hr:r₁.Valid basis.d)
  (hn:2*r₁.beta≤n)(hl:l≤r₁.c):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((r₁.c:ℚ)/l):=by
 have hv:active (pderiv 3 H) 2:=(split_linear htop).1
 have hx:=fun z hz=>simple_regular (hj.aligned z hz) (hh z hz) (he z hz) (hv.silent Dp)
 have h₁:(simple H d₀).Small B₁.S s:=by
  rw[hs.first]
  exact simple_small (WeightCap.of_total hm.ordinary) (after_one 3) hb hs.ordinary
 have h₂:(simple H d₀).Small B₁.T 3:=by
  rw[hs.second]
  exact simple_small hm.index (after_index 3) Dp Dp
 have hc:=(simple H d₀).onCurve hx hj.init hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 refine hc.all hr hn hl ?_
 simpa only[Motion.flow,simple,eval_X] using hj.values
end Aster71.Coast
end
end
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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
theorem linearFiveSurface(hm:Model B₁ H b 5)
  (htop:Clipped.endWeight H≤1)(g:Concrete k₀ family J)
  (hx:Tile B₁ s 3)(hb:b-1≤s)
  (ht:I₀⊆family.labels)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 (117717/(6:ℚ)) ∧
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 2 (117717^2/(6:ℚ)^2):=by
 have h₁:=g.rates.bounds.2.2.2.1
 have h₂:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=Coast.linearFiveCurve (g.jets.sub ht (le_refl 3)) hm.law htop hx.speed hb hh he g.rates
  (by omega) (by omega)
 have hy:(g.rate.c:ℚ)+1≤117717:=by exact_mod_cast g.rates.bounds.2.2.2.2.1
 have hy':(g.rate.c:ℚ)≤117717:=by linarith
 constructor
 · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
 refine(hc.surface (by omega) hx.speed.pos).mono ?_
 rw[div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[pow_two]
 exact mul_le_mul hy' hy (by positivity) (by positivity)
end Aster71.Swell
end
end
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open Coast
theorem JetData.steadyFive[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:90000000000000000≤T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ 6 s 3)
  (hdeg:Law R 3 b₀ 5)(htop:Clipped.endWeight R≤1)(hmax:b₀≤28)(hb₁:b₀=15)(hs₀:s=14)
  (hb₀:b₀-1≤ s)(hs':3≤ s)(hmax':s≤54):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((freshRate 25 48:ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(scalarMotion d R).Small Fin.val 9:=hdeg.second Dp
 have hf:=h.ambientFresh hb hr ⟨by omega,Or.inr ht⟩ hq (hdeg.ordinary.trans hmax)
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(simple R d).Small B₀.S s:=by
  rw[hs.first]
  exact simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hb₀ hs.ordinary
 have h₂:(simple R d).Small B₀.T 3:=by
  rw[hs.second]
  exact simple_small hdeg.index (after_index 3) Dp Dp
 have h₃:pderiv 3 (pderiv 3 R)=0:=(split_linear htop).1.silent Dp
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have ht':=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hcurve:=linearFiveCurve h hdeg htop hs hb₀ hv ha hr (by omega) (by omega)
 obtain⟨extra,steps,spec,hcost⟩:=reserveSimple hr (by decide:25≤28) (by decide:48≤54)
 refine RateCap.mono ?_ (spec.money (l:=6))
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s 3 6 ((r.c+1:ℚ)/6) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.bounds;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hu:pderiv 3 R∉P)
   (htan:Tangent ((simple R d).differential d) P):
   (simple R d).check d b ι (ν Polynomial.X) n r.x∈P↔
   (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∈P:=
  (simple_parallel d R P).check hp le_rfl hu (hp.mul_notMem hu hu) htan
   (simple_global h₃ d) (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
 have hzero:Tangent ((simple R d).differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.delta_Q];exact Ideal.zero_mem _)
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
  (fun hx=>hsep (hD hx)) hzero).mp hf
 have hr':=fun z hz=>simple_regular (h.aligned z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
 obtain⟨htan,hsing⟩:=hH.fiveFresh spec hr (by omega) (h.sub hu (le_refl 3))
  hr' hcost hs h₁ h₂ Dp hs' hmax' hD' hq hdeg.ordinary hb₁ hs₀ hsep haux
 have hI:SteadyJet D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s 3 R:=
  ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,(simple_parallel d R D).tangent hp le_rfl hsep htan,
   (hcomp _ hp hsep htan).mp hsing⟩
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper Dp Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
end Aster71
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! For a linear highest derivative, one separant is sufficient for the full implicit motion. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Coast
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
theorem linearSevenCurve(hj:JetData family ξ u₀ d₀ J I₀ 3 n)(hm:Law H 3 b 7)
  (htop:Clipped.endWeight H≤1)
  (hs:Speeds B₁ l s 5)(hb:b-1≤s)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)(hr:r₁.Valid basis.d)
  (hn:2*r₁.beta≤n)(hl:l≤r₁.c):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((r₁.c:ℚ)/l):=by
 have hv:active (pderiv 3 H) 2:=(split_linear htop).1
 have hx:=fun z hz=>simple_regular (hj.aligned z hz) (hh z hz) (he z hz) (hv.silent Dp)
 have h₁:(simple H d₀).Small B₁.S s:=by
  rw[hs.first]
  exact simple_small (WeightCap.of_total hm.ordinary) (after_one 3) hb hs.ordinary
 have h₂:(simple H d₀).Small B₁.T 5:=by
  rw[hs.second]
  exact simple_small hm.index (after_index 3) Dp Dp
 have hc:=(simple H d₀).onCurve hx hj.init hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 refine hc.all hr hn hl ?_
 simpa only[Motion.flow,simple,eval_X] using hj.values
end Aster71.Coast
end
end
section
/-! The regular sample set carries the two required section rates for every terminal pair. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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
theorem linearSevenSurface(hm:Model B₁ H b 7)
  (htop:Clipped.endWeight H≤1)(g:Concrete k₀ family J)
  (hx:Tile B₁ s 5)(hb:b-1≤s)
  (ht:I₀⊆family.labels)(hh:∀z∈I₀,eval (J z) H=0)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0):
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 (117717/(6:ℚ)) ∧
  RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 2 (117717^2/(6:ℚ)^2):=by
 have h₁:=g.rates.bounds.2.2.2.1
 have h₂:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hc:=Coast.linearSevenCurve (g.jets.sub ht (le_refl 3)) hm.law htop hx.speed hb hh he g.rates
  (by omega) (by omega)
 have hy:(g.rate.c:ℚ)+1≤117717:=by exact_mod_cast g.rates.bounds.2.2.2.2.1
 have hy':(g.rate.c:ℚ)≤117717:=by linarith
 constructor
 · exact hc.mono (div_le_div_of_nonneg_right hy' (by positivity))
 refine(hc.surface (by omega) hx.speed.pos).mono ?_
 rw[div_mul_div_comm,Nat.cast_ofNat,←pow_two (6:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[pow_two]
 exact mul_le_mul hy' hy (by positivity) (by positivity)
end Aster71.Swell
end
end
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open Coast
theorem JetData.steadySeven[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:90000000000000000≤T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ 6 s 5)
  (hdeg:Law R 3 b₀ 7)(htop:Clipped.endWeight R≤1)(hmax:b₀≤28)
  (hb₀:b₀-1≤ s)(hs':5≤ s)(hmax':s≤54):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((freshRate b₀ s:ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(scalarMotion d R).Small Fin.val 9:=hdeg.second Dp
 have hf:=h.ambientFresh hb hr ⟨by omega,Or.inr ht⟩ hq (hdeg.ordinary.trans hmax)
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(simple R d).Small B₀.S s:=by
  rw[hs.first]
  exact simple_small (WeightCap.of_total hdeg.ordinary) (after_one 3) hb₀ hs.ordinary
 have h₂:(simple R d).Small B₀.T 5:=by
  rw[hs.second]
  exact simple_small hdeg.index (after_index 3) Dp Dp
 have h₃:pderiv 3 (pderiv 3 R)=0:=(split_linear htop).1.silent Dp
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have ht':=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hcurve:=linearSevenCurve h hdeg htop hs hb₀ hv ha hr (by omega) (by omega)
 obtain⟨extra,steps,spec,hcost⟩:=reserveSimple hr hmax hmax'
 refine RateCap.mono ?_ (spec.money (l:=6))
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s 5 6 ((r.c+1:ℚ)/6) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.bounds;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hu:pderiv 3 R∉P)
   (htan:Tangent ((simple R d).differential d) P):
   (simple R d).check d b ι (ν Polynomial.X) n r.x∈P↔
   (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∈P:=
  (simple_parallel d R P).check hp le_rfl hu (hp.mul_notMem hu hu) htan
   (simple_global h₃ d) (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
 have hzero:Tangent ((simple R d).differential d) (Ideal.span {R}):=
  Tangent.principal (by
   change Implicit.delta d (after 3) R 3 R∈Ideal.span {R}
   rw[Implicit.delta_Q];exact Ideal.zero_mem _)
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq)
  (fun hx=>hsep (hD hx)) hzero).mp hf
 have hr':=fun z hz=>simple_regular (h.aligned z (hu hz)) (hv z (hu hz)) (ha z (hu hz)) h₃
 obtain⟨htan,hsing⟩:=hH.simpleFresh spec hr (by omega) (h.sub hu (le_refl 3))
  hr' hcost hs h₁ h₂ Dp hs' hmax' hD' hq hdeg.ordinary hmax hsep haux
 have hI:SteadyJet D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s 5 R:=
  ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,(simple_parallel d R D).tangent hp le_rfl hsep htan,
   (hcomp _ hp hsep htan).mp hsing⟩
 exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper Dp Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
end Aster71
end
end
section
-- SixLinearCost
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! Discard the singular contacts and choose a coordinate field and a tile at the regular samples. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
  {a b c d e i j k l m n p q r s t:ℕ}
  {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
  {P Q H:MvPolynomial Coord E}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {family:Family} {J:K→ Coord→E} {I₀:Finset K} {ξ:K →+* E}
    {B₁:Box Coord} {u₀:E} {b₀ u₁:ℕ} {r₁:Rate} {basis:family.Basis}
open Tests
variable {k₀:Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
def linearSize (b:ℕ):=max 5 (b-1)
def linearGross (b u a w:ℕ):ℕ :=
  (rate b u)^2*4*((6*u*a+6*w*b)*4+12*u*w*linearSize b-11*u*w*4)
def LinearPermit (b u a w z:ℕ) :=
  u=6∧linearGross b u a w≤gross b u z 0 ∧
    linearGross b u (b-1) (u-2)≤gross b u (b-1) (u-2)
instance {z:ℕ}:Decidable (LinearPermit b u₁ a w z):=by unfold LinearPermit;infer_instance
theorem linearPrice {s t:ℕ} (hp:core b u₁) (hx:Tile B₁ (linearSize b) 4)
    (hg:linearGross b u₁ a w≤gross b u₁ s t) :
    ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w≤price b u₁ s t:=by
  have h:11*u₁*w*4≤(6*u₁*a+6*w*b)*4+12*u₁*w*linearSize b:=by
    have hv:4≤linearSize b:=by unfold linearSize;omega
    refine (Nat.mul_le_mul_left _ hv).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hx':(linearGross b u₁ a w:ℚ)=36*ticket B₁ 6 b u₁ ((rate b u₁:ℚ)^2) a w:=by
    unfold linearGross
    rw [Nat.cast_mul,Nat.cast_sub h]
    unfold ticket Aster71.Layers.charge
    rw [hx.x,hx.y]
    unfold Census.mixed
    push_cast
    ring
  have hy:=gross_identity (bounds hp).2.2.2.2.2.1.le s t
  have hh:(linearGross b u₁ a w:ℚ)≤gross b u₁ s t:=by exact_mod_cast hg
  linarith only [hx',hy,hh]
theorem linearRegular (h:Full family J H b u₁ I₀) (g:Concrete k₀ family J)
    (hn:income b u₁<I₀.card) (hx:floorCash u₁≤cash b u₁)
    (hp:core b u₁) (hR:ShortEq k₀ H)
    (hu:u₁=6) (htop:Clipped.endWeight H≤1)
    (hφ:Banner.principal φ H) (hf:Fractions φ.toRingHom) :
    ∃ (B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (linearSize b) 4 ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117717/6):=by
  subst u₁
  have hs:clearSet H J I₀⊆I₀:=filter_subset _ _
  have ht:=(clear_price h g hn hx).2
  have hh:=h.restrict hs (card_pos.mp (by have:=ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz => (mem_filter.mp hz).2
  obtain ⟨B,hB⟩:=tile (by decide:0<4) (show 4<linearSize b by unfold linearSize;omega)
  have hb:b≤28:=by unfold core narrow at hp; omega
  have hn:linearSize b≤54:=by unfold linearSize;omega
  have hv:4≤linearSize b:=by unfold linearSize;omega
  have hj:=g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hj
  have hz:=hj.simple_surface g.properties g.rates ht.1 hh.prime hR hh.vanishes he
    hB.speed (hh.model hB.toRoom).law htop hb (le_max_right ..) hv hn
  have hrate:freshRate b (linearSize b)≤rate b 6:=by
    have hb₀:=(bounds hp).1
    interval_cases b <;> decide
  have hcost:((freshRate b (linearSize b):ℚ)^2/(6:ℚ)^2)≤(rate b 6:ℚ)^2/(6:ℚ)^2:=by
    gcongr
  have hT:B.Scene H (clearSet H J I₀) J (fun _ => 1) ((rate b 6:ℚ)^2/(6:ℚ)^2)
      (117717/(6:ℚ)) :=
    ⟨hh.prime,hB.toStandard,(fun z hz => by rw [thick_one,aeval_eq_eval];exact hh.vanishes z hz),
      by simpa using card_pos.mpr hh.nonempty,hz.mono hcost,
      (linearSixSurface (hh.model hB.toRoom) htop g hB (le_max_right ..) hh.inside hh.vanishes he).1,
      by have:0<rate b 6:=by
           unfold rate
           rw [if_neg (by decide:6≠5)]
           exact (by decide:0<88008).trans_le (freshRate_floor _ _)
         positivity,by positivity⟩
  obtain ⟨v,hv⟩:=has_setting (A₀:=((rate b 6:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩
end Aster71.Swell
end
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.YClip18
open Contact Banner Biv
variable{a b c e g h i j l m p q u w y L δ:ℕ}
/-- Here g is the excess of the maximum slope of H over its total degree.
The y=0 case retains the original coupons, including wide boxes. -/
def Funding(b u g y L h l a w m e δ c:ℕ):Prop:=
 if y=0 then Banner.Funding b u L h l a w m e δ c
 else Bevel.Funded b u L h l a w w w (a+w-y) u u (b+g) m e δ c
theorem Funding.bounds(hF:Funding b u g y L h l a w m e δ c):b≤a∧u≤w:=by
 unfold Funding at hF
 split at hF<;>exact⟨hF.meter.size,hF.meter.width⟩
def passes(b u g y a w l c i:ℕ)(x:Swell.Block):Bool:=
 if y=0 then x.nbt3 b u a w l c i else
 let r:=a+w-y
 let t:=b+g
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤r∧a-b≤r-t∧(i=131995*b∨132178*b≤ i)∧132178*b≤j ∧
  e*(j+178286-131071-924)+j+131071*(a-b)≤m*178286) &&
 Bevel.ready a w w w r && Bevel.ready (a-b) (w-u) (w-u) (w-u) (r-t) &&
 Bevel.cornerB b u a w w w r u u t l m e δ c i 924 &&
 Bevel.cornerB b u a w w w r u u t l m e δ c (max i (132178*b)) 1107 &&
 Bevel.cornerB b u a w w w r u u t l m e δ c j 924 &&
 Bevel.cornerB b u a w w w r u u t l m e δ c j 1107 &&
 Bevel.ticketMeter b u a w w w r u u t m e δ
private theorem lower_line18(hf:924≤h)(hh:h≤1107)(hline:OnLine p q 924 h 1107)
  (hi:i=(131071+924)*b∨132178*b≤ i):
  OnLine p q i (max i ((131071+h)*b)) (max i (132178*b)):=by
 rcases hi with hi|hi
 · rw[hi,max_eq_right (Nat.mul_le_mul_right b (Nat.add_le_add_left hf 131071)),
    max_eq_right (Nat.mul_le_mul_right b (by decide:131071+924≤132178))]
   exact((OnLine.fixed p q 131071).add hline).right b
 have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132178 by omega)).trans hi
 rw[max_eq_left hx,max_eq_left hi]
 exact OnLine.fixed ..
theorem coupon18{z:Swell.Block}(ht:a≤l)(hx:passes b u g y a w l c i z=true)
  (hf:924≤h)(hh:h≤1107)(hl:i≤L)(hr:L≤z.top)(hd:(131071+h)*b≤L):
  Biv.allowed (131071+h) L z.depth z.scale ∧
  Funding b u g y L h l a w z.depth z.scale z.charge c:=by
 unfold Funding
 by_cases hy:y=0
 · rw[if_pos hy]
   apply Swell.coupon18 ht _ hf hh hl hr hd
   simpa only[passes,if_pos hy] using hx
 rw[if_neg hy]
 rcases z with ⟨m,e,j,δ⟩
 simp only[passes,if_neg hy,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hL,hL',hi,hj,hk⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 obtain⟨hM,hF⟩:=Bevel.ready_sound hA
 obtain⟨hN,hG⟩:=Bevel.ready_sound hB
 change L≤j at hr
 have ha {x y:ℕ} (hlo:924≤y) (hhi:y≤1107) (hx:x≤j):
   Biv.allowed (131071+y) x m e:=by
  have hv:=Nat.mul_le_mul_left e (show x+178286-(131071+y)≤j+178286-131071-924 by omega)
  exact⟨by omega,(Nat.add_le_add hv hx).trans ((Nat.le_add_right ..).trans hk)⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178286-(131071+h)≤j+178286-131071-924 by omega)
  unfold limitAt
  omega
 refine⟨ha hf hh hr,Bevel.ticketMeter_sound hm,ht,hL,hL',hw,?_⟩
 obtain⟨p,q,hp,hq⟩:=weights hf hh
 have hleft:=max_le hl hd
 have hj':=max_le (hl.trans hr) hj
 have hlow:=ha hf hh (hleft.trans hr)
 have htop:=ha hf hh le_rfl
 have hstep:924≤1107:=by decide
 have h₄:=Bevel.GoodB.linear hp (lower_line18 hf hh hq hi) hq
  (ha le_rfl hstep (hl.trans hr)) hlow (ha hstep le_rfl hj')
  (Bevel.corner_soundB hM hN hF hG h₀) (Bevel.corner_soundB hM hN hF hG h₁)
 have h₅:=Bevel.GoodB.linear hp (OnLine.fixed p q j) hq
  (ha le_rfl hstep le_rfl) htop (ha hstep le_rfl le_rfl)
  (Bevel.corner_soundB hM hN hF hG h₂) (Bevel.corner_soundB hM hN hF hG h₃)
 obtain⟨r,s,hrs,hline⟩:=weights hleft hr
 exact Bevel.GoodB.linear hrs hline (OnLine.fixed r s h) hlow (ha hf hh hr) htop h₄ h₅
end Aster71.Swell.YClip18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.YClip18
open Finset MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner
open scoped Classical Pointwise
variable{k E Φ ι:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {a b c d e g h l m n u w y δ:ℕ}
 {H R:Form k}{S:Axis k}{D:Polynomial k}
 {pin msg:ι→k}{μ:ι→ℕ}{bdr:ℕ→ℕ}
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
def excess(H:Form k):=Bevel.topSlope H-H.totalDegree
theorem excess_le(H:Form k):excess H≤Raw.index H:=by
 unfold excess
 have:=(Bevel.slope_range H).2
 omega
theorem slope_eq(H:Form k):Bevel.topSlope H=H.totalDegree+excess H:=
 (Nat.add_sub_of_le (Bevel.slope_range H).1).symm
/-- The support of a multiple must fit the residual trim y+g-u. -/
theorem residual_trim(hb:b≤a)(hu:u≤w)(h:b+g≤a+w-y)(hy:y≤a+w):
  a-b+(w-u)-(a+w-y-(b+g))=y+g-u:=by omega
def residualVolume(b u g y a w d n:ℕ):=
 if y=0 then columns (a-b) (w-u) (w-u) d n
 else Bevel.volume (a-b) (w-u) (w-u) (w-u) (a+w-y-(b+g)) d n
variable[Fintype ι][CharP k 2130706433]
theorem archive_surplus(hh:Atom R H)(hD:0<D.natDegree)(S:Axis k)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:Funding H.totalDegree (Raw.index H) (excess H) y (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ c):
  let d:=131071+D.natDegree
  let L:=altitude d H
  let n:=limitAt d L m e+D.natDegree*a
  (l+1)*c+(l+1)*residualVolume H.totalDegree (Raw.index H) (excess H) y a w d (n-L) <
   finrank k (archive pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d n):=by
 dsimp only[residualVolume]
 unfold Funding at hM
 by_cases hy:y=0
 · rw[if_pos hy] at hM ⊢
   exact Banner.archive_surplus hh hD hM.large hM.small hM.labels (S.stable (l:=l))
    hf hc hM.meter hM.whole hM.extra
 rw[if_neg hy] at hM ⊢
 obtain⟨hz,hq⟩:=Bevel.index_caps H
 have ht:H∈Bevel.frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H)
   (H.totalDegree+excess H):=Bevel.joint_box.mpr ⟨le_rfl,le_rfl,hz,hq,(slope_eq H).le⟩
 have hs:=Bevel.archive_surplusC hh hD hM.labels hM.root hM.rest ht
  (Bevel.stable_axis (l:=l) S) hf hc hM.meter hM.whole hM.extra
 exact hs.trans_le (Submodule.finrank_mono Bevel.store_sub)
/-- Only the interpolation space is trimmed. The roof, tower and increments
are exactly the ones used by the untrimmed auction. -/
theorem interpolate(hh:Atom R H)(hD:0<D.natDegree)(S:Axis k)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:Funding H.totalDegree (Raw.index H) (excess H) y (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃Y'∈towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),Y'∈roof φ l a w (t+1)∧Y'≠0:=by
 unfold Funding at hM
 split at hM
 · exact Banner.interpolate hh hD (S.stable (l:=l)) hf hc hφ hM ht
 obtain⟨hz,hq⟩:=Bevel.index_caps H
 exact Bevel.interpolateFull hh hD hz le_rfl hq le_rfl (slope_eq H).le (.inl (slope_eq H))
  (Bevel.stable_axis (l:=l) S) hf hc hφ hM ht
end Aster71.Swell.YClip18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.YClip18
open Finset Module MvPolynomial Contact Biv Census Banner Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{F P:MvPolynomial Coord E}
 {a b u w l t s d n:ℕ}
/-- Coefficients satisfying the physical slope bound after scalar extension. -/
def cell(E:Type)[Field E](a w t:ℕ):=
 restrictSupport E (↑(Bevel.tiles a w w w t):Set Shape)
def clipped(φ:MvPolynomial Coord E →ₐ[E] Φ)(a w t:ℕ):=
 (cell E a w t).map φ.toLinearMap
theorem cell_mem:F∈cell E a w t↔ ∀x∈F.support,x∈Bevel.tiles a w w w t:=
 mem_restrictSupport_iff E
instance finite_cell:Module.Finite E (cell E a w t):=
 Module.Finite.of_basis (basisRestrictSupport E _)
instance finite_clipped:Module.Finite E (clipped φ a w t):=by
 unfold clipped
 infer_instance
theorem cell_size(E:Type)[Field E](a w t:ℕ):
  finrank E (cell E a w t)=Bevel.count a w w w t:=by
 rw[cell,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
theorem cell_iff:F∈cell E a w t↔F.totalDegree≤a∧idx F≤w∧Bevel.topSlope F≤t:=by
 rw[cell_mem]
 constructor
 · intro h
   refine⟨Finset.sup_le fun x hx=>(Bevel.tile.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(Bevel.tile.mp (h x hx)).2.1,Finset.sup_le fun x hx=> ?_⟩
   rw[Bevel.slope_eq]
   exact(Bevel.tile.mp (h x hx)).2.2.2.2
 rintro ⟨ha,hw,ht⟩ x hx
 have ho:ord x≤w:=(highest Fin.val F _ hx).trans hw
 have hs:=(highest Bevel.slope F _ hx).trans ht
 rw[Bevel.slope_eq] at hs
 refine Bevel.tile.mpr ⟨(le_totalDegree hx).trans ha,ho,?_⟩
 rw[ord_eq] at ho
 omega
theorem cell_mul(hh:P≠0)(hb:P.totalDegree≤a)(hu:idx P≤w)
  (ht:Bevel.topSlope P≤t):
  P*F∈cell E a w t↔F∈cell E (a-P.totalDegree) (w-idx P) (t-Bevel.topSlope P):=by
 by_cases hf:F=0
 · rw[hf,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[cell_iff,cell_iff,totalDegree_mul_of_isDomain hh hf,idx,Bevel.topSlope,
  weight_mul _ hh hf,weight_mul _ hh hf]
 unfold idx Bevel.topSlope at *
 omega
theorem clipped_size(hp:principal φ P)(hh:P≠0)(hb:P.totalDegree≤a)(hu:idx P≤w)
  (ht:Bevel.topSlope P≤t):
  finrank E (clipped φ a w t)=Bevel.count a w w w t -
   Bevel.count (a-P.totalDegree) (w-idx P) (w-idx P) (w-idx P) (t-Bevel.topSlope P):=by
 have hk:cell E a w t⊓LinearMap.ker φ.toLinearMap =
   (cell E (a-P.totalDegree) (w-idx P) (t-Bevel.topSlope P)).map (LinearMap.mulLeft E P):=by
  ext F
  rw[Submodule.mem_inf,LinearMap.mem_ker]
  change F∈cell E a w t∧φ F=0↔_
  rw[hp F]
  constructor
  · rintro ⟨hF,G,rfl⟩
    exact⟨G,(cell_mul hh hb hu ht).mp hF,rfl⟩
  rintro ⟨G,hG,rfl⟩
  exact⟨(cell_mul hh hb hu ht).mpr hG,dvd_mul_right _ G⟩
 have hx:Function.Injective (LinearMap.mulLeft E P):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (cell E a w t)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,hk,inj_map_dim _ hx,cell_size,cell_size] at hg
 exact Nat.eq_sub_of_add_eq hg
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{H:Form k}
theorem first_rank(hp:principal φ (toE H))(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:Raw.index H≤w)(ht:H.totalDegree+excess H≤t)(l:ℕ):
  finrank E (Banner.palette l (clipped φ a w t))=(l+1)*(Bevel.count a w w w t -
   Bevel.count (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H)
    (t-(H.totalDegree+excess H))):=by
 have he:Bevel.topSlope (toE H)=H.totalDegree+excess H:=by
  rw[←slope_eq,Bevel.topSlope,Bevel.topSlope,weightedTotalDegree,Raw.base_support]
  rfl
 rw[palette_dim,clipped_size hp (Raw.base_ne hh) ((Raw.base_degree H).le.trans hb)
  ((Raw.base_index H).le.trans hu) (he.le.trans ht),Raw.base_degree,Raw.base_index,he]
theorem project_clipped(φ:MvPolynomial Coord E →ₐ[E] Φ){P:Labels k}
  (hp:P∈Bevel.shelf k l a w w w t):
  project k φ P∈Banner.palette l (clipped φ a w t):=by
 obtain⟨hd,hf⟩:=Bevel.in_shelf.mp hp
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),cell_mem.mpr ?_,rfl⟩
 intro x hx
 rw[Raw.base_support] at hx
 exact Bevel.member.mp (hf i) _ hx
end Aster71.Swell.YClip18
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.YClip18
open Finset Module MvPolynomial Contact Biv Census Banner Koala73.Geometry Koala73.Loom Raw
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {a b c e g u w l t s d n m y δ:ℕ}
 {ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{H R:Form k}
 {S:Axis k}{D:Polynomial k}{π:Labels k →ₗ[k] Labels k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
def effective(b u g y a w:ℕ):=
 Bevel.valueCount a w w w (a+w-y) -
  Bevel.valueCount (a-b) (w-u) (w-u) (w-u) (a+w-y-(b+g))
theorem initial_limit(hp:principal φ (toE H))(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:Raw.index H≤w)(ht:H.totalDegree+excess H≤a+w-y)
  (h₀:Bevel.ready a w w w (a+w-y)=true)
  (h₁:Bevel.ready (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H)
   (a+w-y-(H.totalDegree+excess H))=true)
  {U:Submodule E (Polynomial Φ)}(hU:U≤Banner.palette l (clipped φ a w (a+w-y))):
  finrank E U≤(l+1)*effective H.totalDegree (Raw.index H) (excess H) y a w:=by
 obtain⟨hm,hf⟩:=Bevel.ready_sound h₀
 obtain⟨hn,hg⟩:=Bevel.ready_sound h₁
 have h:=Submodule.finrank_mono hU
 rw[first_rank hp hh hb hu ht l,←Bevel.valueCount_eq hf hm,←Bevel.valueCount_eq hg hn] at h
 exact h
/-- An arbitrary bound for every retained layer. The clipped bound may be used
on the initial layer alone, with the ordinary roof in all subsequent layers. -/
def Ledger(φ:MvPolynomial Coord E →ₐ[E] Φ)(pin msg:ι→k)(μ:ι→ℕ)
  (H:Form k)(D:Polynomial k)(π:Labels k →ₗ[k] Labels k)
  (l a w d n y c:ℕ):Prop:=
 ∃(last:ℕ) (cost:ℕ→ℕ),(∑r∈range last,cost r)≤(l+1)*c ∧
  (∀r<last,∀U:Submodule E (Polynomial Φ),U≤towerSpace φ pin msg μ H D π l a w d n r →
   U≤roof φ l a w (w+1)→(0<y→U≤Banner.palette l (clipped φ a w (a+w-y))) →
   finrank E U≤cost r) ∧
  (∀P∈towerSpace φ pin msg μ H D π l a w d n last,P∈roof φ l a w (w+1)→ P=0)
private theorem Ledger.stop(hh:Atom R H)(hp:principal φ (toE H))
  (hL:Ledger φ pin msg μ H D π l a w d n y c)
  {V:Submodule k (Labels k)} [Module.Finite k V]
  (hv:V≤archive pin msg μ H D π l a w d n)
  (hV:0<y→V≤Bevel.shelf k l a w w w (a+w-y))
  {extra:ℕ}(bound:∀last,(∀P∈layer V H l a w d n last,Polynomial.C H∣P) →
   finrank k (layer V H l a w d n last)≤extra)
  (hs:(l+1)*c+extra<finrank k V):False:=by
 obtain⟨last,cost,hc,hpay,hend⟩:=hL
 have hz:=project_faithful hp hh
 have hh':V≤physically k l a w d n:=hv.trans archive_le
 have hroof (P:Labels k) (hP:P∈V):=project_cap φ (physically_le (hh' hP))
 have hstop:∀P∈layer V H l a w d n last,Polynomial.C H∣P:=by
  intro P hP
  exact zero_factor hz (hend _ (enters ⟨hv hP.1,hP.2⟩) (hroof _ hP.1))
 have hlim:∀r<last,layerLimit E (project k φ) (layer V H l a w d n r) (cost r):=by
  intro r hr t f hf hi
  let U:=fleet E (project k φ) (layer V H l a w d n r)
  have h₀:U≤towerSpace φ pin msg μ H D π l a w d n r:=
   Submodule.span_mono (Set.image_mono fun _ h=>⟨hv h.1,h.2⟩)
  have h₁:U≤roof φ l a w (w+1):=by
   apply Submodule.span_le.mpr
   rintro _ ⟨P,hP,rfl⟩
   exact hroof _ hP.1
  have h₂:0<y→U≤Banner.palette l (clipped φ a w (a+w-y)):=by
   intro hy
   apply Submodule.span_le.mpr
   rintro _ ⟨P,hP,rfl⟩
   exact project_clipped φ (hV hy hP.1)
  letI:Module.Finite E U:=Submodule.finiteDimensional_of_le h₁
  have hx:Submodule.span E (Set.range fun i=>project k φ (f i))≤U:=by
   apply Submodule.span_le.mpr
   rintro _ ⟨i,rfl⟩
   exact enters (hf i)
  have ht:=Submodule.finrank_mono hx
  rw[finrank_span_eq_card hi,Fintype.card_fin] at ht
  exact ht.trans (hpay r hr _ h₀ h₁ h₂)
 have hb:=layer_bill hz hlim
 rw[layer_start hh'] at hb
 exact hs.not_ge (hb.trans (Nat.add_le_add hc (bound _ hstop)))
variable[Fintype ι][CharP k 2130706433]
theorem ledger_forbid(hh:Atom R H)(hD:0<D.natDegree)(S:Axis k)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hp:principal φ (toE H))
  (hM:Funding H.totalDegree (Raw.index H) (excess H) y (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ c)
  (hL:Ledger φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   y c):False:=by
 unfold Funding at hM
 split at hM
 next hy=>
  have hs:=Banner.archive_surplus hh hD hM.large hM.small hM.labels (S.stable (l:=l))
   hf hc hM.meter hM.whole hM.extra
  exact hL.stop hh hp le_rfl (by omega) (fun _ h=>layer_stop archive_le h) hs
 obtain⟨hz,hq⟩:=Bevel.index_caps H
 have ht:H∈Bevel.frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H)
   (H.totalDegree+excess H):=Bevel.joint_box.mpr ⟨le_rfl,le_rfl,hz,hq,(slope_eq H).le⟩
 have hs:=Bevel.archive_surplusC hh hD hM.labels hM.root hM.rest ht
  (Bevel.stable_axis (l:=l) S) hf hc hM.meter hM.whole hM.extra
 exact hL.stop hh hp Bevel.store_sub (fun _=>Bevel.store_le.trans (palette_mono le_rfl Bevel.stock_le))
  (fun _ h=>Bevel.layer_stopC (.inr le_rfl) (.inr le_rfl) (.inl (slope_eq H)) Bevel.store_le h) hs
end Aster71.Swell.YClip18
end
end
