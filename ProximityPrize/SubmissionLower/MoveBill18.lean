import ProximityPrize.SubmissionLower.YFast18
import ProximityPrize.SubmissionLower.DiscMark18
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.MarkMove18
open Finset Module MvPolynomial Contact Biv Census Banner Koala73.Geometry Koala73.Loom Raw YClip18
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E Φ:Type} [Field k][Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {a b c e g u w l t s d n m r h L U:ℕ}
 {ι:Type}{pin msg:ι→k}{μ χ:ι→ℕ}{H R:Form k}
 {S:Axis k}{D:Polynomial k}{π:Labels k →ₗ[k] Labels k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
structure Bill where
 base:ℕ
 slope:ℕ
 gain:ℕ
def Bill.test(b u a w l m e r t:ℕ)(x:Bill):Bool:=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b∧a≤l) &&
 Biv.hot (a-b) (w-u) m &&
 Tests.check (fun j=>Tests.check (fun v=>decide
  (costFast a w (m-e*(v+t*j))+x.gain*j ≤
   x.base+x.slope*v+costFast (a-b) (w-u) (m-e*(v+t*j)-v)))
  (b+u+1)) (r+1)
def Bill.pays(b u a w l m e t L h n c s U:ℕ)(x:Bill):Prop:=
 let z:=limitAt (131071+h) (L+t*n) m e
 debit l a w b u z h x.base c+(l+1)*(x.slope*s) <
  credit l a w b u z L h+(l+1)*(x.gain*U)
structure Funding(b u a w l m e r t L h n c s U:ℕ) (x:Bill):Prop where
 test:x.test b u a w l m e r t=true
 allowed:Biv.allowed (131071+h) (L+t*n) m e
 whole:L+131071*(a-b)≤limitAt (131071+h) (L+t*n) m e
 paid:x.pays b u a w l m e t L h n c s U
variable{x:Bill}
theorem Funding.bounds(f:Funding b u a w l m e r t L h n c s U x):
  b≤a∧u≤w∧w≤a∧w-u≤a-b∧a≤l:=by
 have h':=f.test
 simp only[Bill.test,Bool.and_eq_true,decide_eq_true_eq] at h'
 exact h'.1.1
variable[Fintype ι][CharP k 2130706433]
theorem Bill.reserve_bound(h:x.test H.totalDegree (Raw.index H) a w l m e r t=true)
  (hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(hχ:∀i,χ i≤r)(d n:ℕ):
  columns a w w d n+x.gain*(∑i,χ i)≤262144*x.base+x.slope*(∑i,μ i)+
   finrank k (reserve pin msg (fun i=>m-e*(μ i+t*χ i)) H a w d n):=by
 let q (i:ι):=m-e*(μ i+t*χ i)
 let f (i:ι):=modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (q i)
 let T (i:ι):=Contact.Image (pin i) (q i) ⧸ shadow H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (q i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=physical k a w w d n)
  (W:=reserve pin msg q H a w d n) (P:=T) f (by
   intro F hF hh
   refine in_reserve.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zero.mp (hh i)
   exact⟨G,hg⟩)
 rw[physical_dim] at ht
 have bill (i:ι):finrank k ((physical k a w w d n).map (f i))+x.gain*χ i ≤
   x.base+x.slope*μ i:=by
  simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hb,hu,hw,hw',_⟩,hhot⟩,hfee⟩:=h
  obtain⟨z,hm,hth⟩:=Biv.hot_sound hw' hhot
  have hj:=Tests.checked hfee (Nat.lt_succ_of_le (hχ i))
  have hf:=of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le (contact_bound hH (hp i).divides)))
  have hh:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
   hb hu (hp i) hth (show q i-μ i≤z by unfold q;omega)
   (physical k a w w d n) phys_le
  rw[cost_fast hw,cost_fast hw'] at hh
  unfold f q
  unfold q at hh
  omega
 have hs:=sum_le_sum (s:=univ) fun i _=>bill i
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
theorem archive_surplus(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hp:∀P∈rack k l a w,π P∈rack k l a w)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hχ:∀i,χ i≤r)
  (hM:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n c (∑i,μ i) (∑i,χ i) x):
  let z:=limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e
  (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   (131071+D.natDegree) (z+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (archive pin msg (fun i=>m-e*(μ i+t*χ i)) H D π l a w (131071+D.natDegree)
    (z+D.natDegree*a)):=by
 obtain⟨hb,hu,ha,hw,hl⟩:=hM.bounds
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let z:=limitAt (131071+h) (L+t*n) m e
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lower a w (131071+h) (z+h*a)
 have h₂:=residual_columns hM.whole (w-u) h
 have h₃:=full_rank hD ha le_rfl hl
 have h₄:=full_rank hD hw (Nat.sub_le _ _) hl
 have h₅:=Bill.reserve_bound hM.test hh hf hc hχ (131071+h) (z+h*a)
 have h₆:=archive_rank hh hD hb hu hp pin msg (fun i=>m-e*(μ i+t*χ i))
  (131071+h) (z+h*a)
 exact pay (l+1) a z L h x.base c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
  (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
  (poleBox a w) (poleBox (a-b) (w-u)) _ _ h₁ h₂ h₃ h₄ h₅ h₆ hM.paid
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
  (hM:Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
   D.natDegree n c (∑i,μ i) (∑i,χ i) x)
  (hL:YClip18.Ledger φ pin msg (fun i=>m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a)
   0 c):False:=by
 have hs:=archive_surplus hh hD (S.stable (l:=l)) hf hc hχ hM
 exact stop hh hp hL le_rfl (by omega) (fun _ h=>layer_stop archive_le h) hs
end Aster71.Swell.MarkMove18
end
