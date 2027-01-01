import ProximityPrize.SubmissionLower.YCost18
import ProximityPrize.SubmissionLower.MovePlan18
import ProximityPrize.SubmissionLower.AngularTier18
set_option autoImplicit false
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Gable19
open Finset Module MvPolynomial Contact Biv Census Banner Koala73.Geometry Koala73.Loom Raw YClip18
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {a b c e g u w l t s d n m r h L U y i j v:ℕ}
 {ι:Type}{pin msg:ι→k}{μ χ:ι→ℕ}{H R:Form k}
 {S:Axis k}{D:Polynomial k}{π:Labels k →ₗ[k] Labels k}
 {F:ℕ→ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Bevel
structure Price where
 base:ℕ
 slope:ℕ
 gain:ℕ
def Price.check(b u g y a w l m e r t:ℕ)(F:ℕ→ℕ)(x:Price):Bool:=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b∧a≤l∧0<y∧b+g≤a+w-y) &&
 Flat.hotTest (a-b) (w-u) m &&
 Tests.check (fun i=>Tests.check (fun j=>
  let f:=x.base+x.slope*F j
  decide (x.gain*i≤f) &&
   Flat.testOrder b u a w y (b+g) (m-e*(j+t*i)) j (f-x.gain*i))
  (b+u+1)) (r+1)
variable{x:Price}
def Price.pays(b u g y a w l m e t L h n c s U:ℕ)(x:Price):Prop:=
 let z:=limitAt (131071+h) (L+t*n) m e
 Bevel.debitC l a w w w (a+w-y) u u (b+g) b u z h x.base c+(l+1)*(x.slope*s) <
  Bevel.creditC l a w w w (a+w-y) u u (b+g) b u z L h+(l+1)*(x.gain*U)
structure Funds(b u g y a w l m e r t L h n c s U:ℕ) (F:ℕ→ℕ) (x:Price):Prop where
 test:x.check b u g y a w l m e r t F=true
 allowed:Biv.allowed (131071+h) (L+t*n) m e
 whole:L+131071*(a-b)≤limitAt (131071+h) (L+t*n) m e
 paid:x.pays b u g y a w l m e t L h n c s U
 root:Bevel.ready a w w w (a+w-y)=true
 trim:y+g≤w
 rest:Bevel.ready (a-b) (w-u) (w-u) (w-u) (a+w-y-(b+g))=true
theorem Funds.bounds(f:Funds b u g y a w l m e r t L h n c s U F x):
  b≤a∧u≤w∧w≤a∧w-u≤a-b∧a≤l∧0<y∧b+g≤a+w-y:=by
 have h':=f.test
 simp only[Price.check,Bool.and_eq_true,decide_eq_true_eq] at h'
 exact h'.1.1
variable[CharP k 2130706433]
theorem Price.fee(hH:H∈Bevel.frame k b u u u (b+g))
  (h:x.check b u g y a w l m e r t F=true)
  {α β:k}(hp:Precision α β H j)(hj:j≤b+u)(hi:i≤r)(d n:ℕ):
  let cost:=m-e*(j+t*i)
  let cut:=Flat.localCap b u a w y cost-(b+g)
  finrank k ((Bevel.stock k a w w w (a+w-y) d n).map
   (Bevel.modTestC H α β (a-b) (w-u) (w-u) (w-u) cut cost))+x.gain*i ≤
   x.base+x.slope*F j:=by
 dsimp only
 simp only[check,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,_,_,_,_,hl⟩,ht⟩,hs⟩:=h
 obtain⟨z,ht,hB⟩:=Flat.hotTest_sound ht
 have he0:=Tests.checked hs (Nat.lt_succ_of_le hi)
 have he:=Tests.checked he0 (Nat.lt_succ_of_le hj)
 simp only[Flat.testOrder,Bool.and_eq_true,decide_eq_true_eq] at he
 obtain⟨hf,⟨hz,ha,hv⟩,hs⟩:=he
 let d₀:=m-e*(j+t*i)
 let trim:=Flat.localTrim b u a w y d₀
 have hc:a+w-y≤Flat.localCap b u a w y d₀:=
  Nat.sub_le_sub_left (min_le_left ..) _
 have hl':Bevel.stock k a w w w (a+w-y) d n ≤
   Bevel.frame k a w w w (Flat.localCap b u a w y d₀):=by
  intro P hP
  obtain⟨h0,h1,h2,h3,h4⟩:=Bevel.joint_box.mp (Bevel.stock_le hP)
  exact Bevel.joint_box.mpr ⟨h0,h1,h2,h3,h4.trans hc⟩
 have hx:=Bevel.modTest_boundC hH hb hu hu hu (hl.trans hc) hp hB
  (show d₀-j≤z by unfold d₀;omega) _ hl'
 have hh:=Flat.step_sound (Flat.plain_of ha) (Flat.plain_of hv) hs
 have heq:Flat.localCap b u a w y d₀-(b+g)=a-b+(w-u)-(trim+(b+g)-(b+u)):=by
  unfold Flat.localCap
  have:b+u≤b+g+trim:=hz
  omega
 rw[heq] at hx ⊢
 dsimp only[trim,d₀,Flat.localCap] at hx hh ⊢
 omega
end Aster71.Swell.Gable19
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 4400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Gable19
open Finset Module MvPolynomial Contact Biv Census Banner Koala73.Geometry Koala73.Loom Raw YClip18
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {a b c e g u w l t s d n m r h L U y i j v:ℕ}
 {ι:Type}{pin msg:ι→k}{μ χ:ι→ℕ}{H R:Form k}
 {S:Axis k}{D:Polynomial k}{π:Labels k →ₗ[k] Labels k}
 {F:ℕ→ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
open Bevel
variable[Fintype ι][CharP k 2130706433]{x:Price}
theorem Price.reserve(h:x.check H.totalDegree (Raw.index H) g y a w l m e r t F=true)
  (hh:H∈Bevel.frame k H.totalDegree (Raw.index H) (Raw.index H) (Raw.index H) (H.totalDegree+g))
  (hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(hχ:∀i,χ i≤r)(d n:ℕ):
  Bevel.volume a w w w (a+w-y) d n+x.gain*(∑i,χ i) ≤
   262144*x.base+x.slope*(∑i,F (μ i)) +
   finrank k (reserveC pin msg (fun i=>m-e*(μ i+t*χ i)) H a w w w (a+w-y) d n):=by
 let q (i:ι):=m-e*(μ i+t*χ i)
 let cap (i:ι):=Flat.localCap H.totalDegree (Raw.index H) a w y (q i)-(H.totalDegree+g)
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
  (w-Raw.index H) (cap i) (q i)
 let T (i:ι):=Contact.Image (pin i) (q i) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) (w-Raw.index H) (cap i) (q i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=Bevel.stock k a w w w (a+w-y) d n)
  (W:=reserveC pin msg q H a w w w (a+w-y) d n) (P:=T) f (by
   intro G hG hx
   refine in_reserveC.mpr ⟨hG,fun i=> ?_⟩
   obtain⟨P,_,hp⟩:=modTest_zeroC.mp (hx i)
   exact⟨P,hp⟩)
 rw[Bevel.stock_dim] at ht
 have pay (i:ι):finrank k ((Bevel.stock k a w w w (a+w-y) d n).map (f i))+x.gain*χ i ≤
   x.base+x.slope*F (μ i):=
  Price.fee hh h (hp i) (contact_bound hH (hp i).divides) (hχ i) d n
 have hs:=sum_le_sum (s:=univ) fun i _=>pay i
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_univ,hc,smul_eq_mul,←mul_sum,←mul_sum] at hs
 apply(Nat.add_le_add_right ht _).trans
 rw[add_right_comm]
 exact Nat.add_le_add_right hs _
private theorem pay(z a n L h δ c x y t s v r C₀ C₁ T₀ T₁ P₀ P₁ E₀ E₁ A B:ℕ)
  (h₁:(n+h*a)*C₀≤x+(131071+h)*T₀)
  (h₂:(n+h*a)*C₁=y+(131071+h)*T₁+L*C₁)
  (h₃:t+h*(z*T₀)=h*(z*(a*C₀+P₀)+E₀))
  (h₄:s+h*(z*T₁)=h*(z*(a*C₁+P₁)+E₁))
  (h₅:x+B≤262144*δ+A+v)(h₆:z*v+s≤t+r)
  (h₇:z*(n*C₁+131071*T₀+h*P₀+262144*δ+c)+h*E₀+z*A <
   z*(n*C₀+L*C₁+131071*T₁+h*P₁)+h*E₁+z*B):
  z*c+z*y<r:=by
 have hu:=Nat.mul_le_mul_left z h₁
 have hw:=Nat.mul_le_mul_left z h₅
 have hv:=congrArg (z * ·) h₂
 clear h₁ h₂ h₅
 ring_nf at hu hw hv h₃ h₄ h₆ h₇ ⊢
 omega
private theorem stop{y:ℕ}(hh:Atom R H)(hp:principal φ (toE H))
  (hL:YClip18.Ledger φ pin msg μ H D π l a w d n y c)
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
theorem ledger_forbid(hh:Atom R H)(hD:0<D.natDegree)(S:Axis k)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)
  (hp:principal φ (toE H))
  (hM:Funds H.totalDegree (Raw.index H) (excess H) y a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n c (∑i,F (μ i)) (∑i,χ i) F x)
  (hL:YClip18.Ledger φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a)
   y c):False:=by
 obtain⟨hz,hq⟩:=Bevel.index_caps H
 let b:=H.totalDegree
 let u:=Raw.index H
 let g:=excess H
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let z:=limitAt (131071+h) (L+t*n) m e
 let top:=a+w-y
 let left:=top-(b+g)
 have ht:H∈Bevel.frame k b u u u (b+g):=
  Bevel.joint_box.mpr ⟨le_rfl,le_rfl,hz,hq,(slope_eq H).le⟩
 obtain⟨hb,hu,_,_,hl,hy,hs⟩:=hM.bounds
 have hty:y+g≤w:=hM.trim
 have h₁:=Bevel.linear_lowerC a w w w top (131071+h) (z+h*a)
 have h₂:=Bevel.residual_columnsC hM.whole (w-u) (w-u) (w-u) left h
 have h₃:=Bevel.exact_rank hD (show a≤a from le_rfl) hl (show a≤top by unfold top;omega) w w w
 have h₄:=Bevel.exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl (show a-b≤left by unfold left top;omega)
  (w-u) (w-u) (w-u)
 have h₅:=Price.reserve hM.test ht hh hf hc hχ (131071+h) (z+h*a)
 have h₆:=Bevel.store_rank hh hD hb hu hu hu hs ht (Bevel.stable_axis (l:=l) S)
  pin msg (fun i=>m-e*(μ i+t*χ i)) (131071+h) (z+h*a)
 have hp':=pay (l+1) a z L h x.base c _ _ _ _ _ _
  (Bevel.count a w w w top) (Bevel.count (a-b) (w-u) (w-u) (w-u) left)
  (Bevel.degree a w w w top) (Bevel.degree (a-b) (w-u) (w-u) (w-u) left)
  (Bevel.depth a w w w top) (Bevel.depth (a-b) (w-u) (w-u) (w-u) left)
  (Bevel.poles a w w w top) (Bevel.poles (a-b) (w-u) (w-u) (w-u) left)
  _ _ h₁ h₂ h₃ h₄ h₅ h₆ hM.paid
 exact stop hh hp hL Bevel.store_sub (fun _=>Bevel.store_le.trans (palette_mono le_rfl Bevel.stock_le))
  (fun _ h=>Bevel.layer_stopC (.inr le_rfl) (.inr le_rfl) (.inl (slope_eq H)) Bevel.store_le h) hp'
end Aster71.Swell.Gable19
end
end
section
/-! Combining the angular ledger with physical trimming. -/
namespace Aster71.Swell.Gable19
open Finset Module Contact Banner Biv Raw Deck
open scoped Classical
local notation "Coord" => Fin 4
variable{k E Φ ι:Type} [Field k][Field E][Field Φ][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:Form k}{D:Polynomial k}
  {π:Labels k →ₗ[k] Labels k}{pin msg:ι→k}{μ:ι→ℕ}
  {o:Tiers}{N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→ Polynomial Φ→ Prop}
  {a w b l t d n y:ℕ}
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
theorem selected(hy:0<y)
  (hr:∀U:Submodule E (Polynomial Φ),U≤Banner.palette l (YClip18.clipped φ a w (a+w-y))→finrank E U≤b)
  (htest:Ledger18.test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀U:Submodule E (Polynomial Φ),U≤roof φ l a w (w+1) →
    (∀h∈U,h≠0→ ¬P i h)→finrank E U≤L i)
  (hend:∀h∈roof φ l a w (w+1),h≠0→ P t h)
  (hp:YClip18.Ledger φ pin msg μ H D π l a w d n y o.cap→False):
  ∃i y,N i y=true∧ ∃h∈towerSpace φ pin msg μ H D π l a w d n y,
   h∈roof φ l a w (w+1)∧h≠0∧P i h:=by
 let W:=fun r=>towerSpace φ pin msg μ H D π l a w d n r⊓Banner.palette l (YClip18.clipped φ a w (a+w-y))
 have hw:Antitone W:=by
  intro i j hij
  exact inf_le_inf_right _ (slower hij)
 have hle (r:ℕ):W r≤roof φ l a w (w+1):=by
  refine le_trans inf_le_left ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact project_cap φ (physically_le (archive_le hh.1))
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le (hle r)
 simp only[Ledger18.test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,hcost⟩:=htest
 by_contra! hbad
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=
  fun i y h=>hbound i y h _ (hle y) (fun v hv he=>hbad i y h v hv.1 (hle _ hv) he)
 have hi:=hr (W 0) inf_le_right
 have hsum:=(Ledger18.integrate hfin hw hi hpath hc).2.trans hcost
 rw[Nat.Ico_zero_eq_range] at hsum
 refine hp ⟨o.z,_,hsum,?_,?_⟩
 · intro r _ U hu _ hx
   letI:=hfin r
   exact Submodule.finrank_mono (show U≤W r from le_inf hu (hx hy))
 intro h hh h₀
 by_contra hn
 exact hbad t _ ht _ hh h₀ hn (hend _ h₀ hn)
end Aster71.Swell.Gable19
end
