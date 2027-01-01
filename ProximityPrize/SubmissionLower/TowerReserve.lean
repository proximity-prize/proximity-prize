-- Adapted from Mahmoud514, PR 1028, for the existing 71.19 volume checks at height 131994.
import ProximityPrize.SubmissionLower.TiltMassMoments
import ProximityPrize.SubmissionLower.TiltRim7113
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
variable{k ι:Type} [Field k]
 {a w m z p R y d n c C N L l:ℕ}
def facetCollect(k:Type)[Field k](a w z p R L d n:ℕ):=
 seriesSpace k (tiles a w z p R L) (fun x=>n-d*x.degree)
instance facetFinite:Module.Finite k (facetCollect k a w z p R L d n):=space_finite
theorem facetPhysical(hz:z≤l):
  facetCollect k a w z p R L d n≤Contact.physical k a w l d n:=by
 intro F hF
 apply series_mem.mpr
 intro x hx
 obtain⟨ha,hb⟩:=series_mem.mp hF x hx
 obtain⟨hd,hw,h₃,_⟩:=tile.mp ha
 exact⟨Contact.entry.mpr ⟨hd,hw,h₃.trans hz⟩,hb⟩
theorem facetMapped(α β:k)(a w z p R L m d n:ℕ):
  (facetCollect k a w z p R L d n).map (channel α β m)≤targets α a w z p R L m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>mono_tile α β m (series_mem.mp hF x hx).1 _
theorem facetEstimate[Fintype ι](pin msg:ι→k)(hz:z≤l)
  (a w p R L m d n:ℕ):
  volume a w z p R L d n≤Fintype.card ι*bill a w z p R L m +
   finrank k (vault pin msg m a w l d n):=by
 rw[show volume a w z p R L d n=finrank k (facetCollect k a w z p R L d n)
  from (series_dim ..).symm]
 refine(simultaneous (P:=fun i=>Image (pin i) m) (V:=facetCollect k a w z p R L d n)
  (W:=vault pin msg m a w l d n) (fun i=>channel (pin i) (msg i) m)
  (fun _ hF he=>mem_vault.mpr
   ⟨facetPhysical hz hF,fun i=>channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (facetMapped ..)).trans (targets_bound ..)
theorem facetVolume(ha:w≤a)(hl:2*w≤L)(hn:d*a≤n)
  (hs:rectangle (massAt a w z p R L d n) (w+1) 256=N):
  volume a w z p R L d n=N:=by
 rw[mass ha hl hn]
 rwa[rectangle_eq] at hs
theorem facetNoTrim(h:m+w≤a+2*z+4):
  Trim.errorFix a w z m=0:=by
 have hv:Trim.arg w m a z=0:=by unfold Trim.arg;omega
 simp[Trim.errorFix,hv,Trim.correction]
theorem facetNoSurplus(h:m+w+y≤a+4*z):
  Bevel.surplus a w z y m=0:=by
 refine sum_eq_zero ?_
 rintro ⟨i,j,b,r⟩ ht
 rw[mem_pocket] at ht
 change na1U (height a w i j m-r-4*(z-b))=0
 have h₁:height a w i j m-r-4*(z-b)=0:=by
  unfold height
  omega
 rw[h₁]
 decide
/-- The exact correction is needed because the fourth equation subtracts a bill. -/
theorem facetFee(hg:Guards a w z p R y m)(hr:Rim a w z p R m)
  (ha:Hinge.allowed a w z p m=true)
  (hc:m+w≤a+p+1)(ht:m+w≤a+2*z+4)(hs:m+w+y≤a+4*z)
  (hp:naV1 w z p R m=36*(C:ℤ))
  (hv:Hinge.value a w z p m=12*((c+C+fastLine a w y m:ℕ):ℤ)):
  bill a w z p R (a+w-y) m=c:=by
 have h:=Hinge.bill_value (Hinge.allowed_scope ha)
 rw[no_tail hc,facetNoTrim ht,hv,fastLine_eq] at h
 have h₁:=balance hr
 rw[reindex hr] at h₁
 rw[packed_eq] at hp
 have h₂:=delta hr
 rw[flat,charge_sum hg,split_gain,facetNoSurplus hs] at h₂
 omega
theorem facetBound[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144)
  (hz:z≤l)(hb:bill a w z p R L m=c)(hv:volume a w z p R L d n=C)
  (hu:262144*c+N≤C):
  N≤finrank k (vault pin msg m a w l d n):=by
 have h:=facetEstimate pin msg hz a w p R L m d n
 rw[hi,hb,hv] at h
 omega
end Aster71.Bevel.Tilt
end
end
section
namespace Aster71.Tickets.Fourth
variable{a b c s e f v E G V:ℕ}
def coinCount(e f c v:ℕ):=
 min (f+min e f) (min (2*v) (v+min e c))
def earned(a b s t:ℕ):=
 min (a+t) (min (s+t) (s+(b+t)/2))
private theorem minStep{i j k l:ℕ}(ha:i≤k)(hb:j≤l):
  min i j≤ min k l:=by omega
theorem gainIncrease(h:e≤E)(a b c s:ℕ):
  gain a b c s e≤gain a b c s E:=by
 unfold gain limit
 exact minStep (minStep (by omega) (by omega))
  (minStep (minStep (minStep (by omega) (by omega)) (minStep (by omega) (by omega)))
   (minStep (by omega) (by omega)))
theorem paidIncrease(h:e≤E)(a b s:ℕ):
  earned a b s e≤earned a b s E:=by
 unfold earned
 exact minStep (by omega) (minStep (by omega) (by omega))
theorem paidMeet(a b s i j:ℕ):earned a b s (min i j)=min (earned a b s i) (earned a b s j):=by
 rcases Nat.le_total i j with h|h
 · rw[Nat.min_eq_left h,Nat.min_eq_left (paidIncrease h a b s)]
 · rw[Nat.min_eq_right h,Nat.min_eq_right (paidIncrease h a b s)]
theorem capDisplay(a b c s e f v:ℕ):
  capGain a b c s e f v =
  min (gain a b c s (min e f)) (earned a b s (coinCount e f c v)):=by
 have h₁ (r:ℕ):min (min (a+f+r) (s+f+r)) ((2*s+b+f+r)/2) =
   earned a b s (f+r):=by
  unfold earned
  rw[Nat.min_assoc,Nat.add_assoc a,Nat.add_assoc s]
  rw[show(2*s+b+f+r)/2=s+(b+(f+r))/2 by omega]
 unfold capGain pairedGain coinCount
 dsimp only
 rw[h₁,Nat.min_assoc,paidMeet]
 rfl
theorem coinMeet(he:e≤E)(hf:f≤G)(hv:v≤V)(ht:v+c≤2*e+1):
  coinCount e f c v=min (coinCount e G c v) (coinCount E f c V):=by
 unfold coinCount
 apply le_antisymm
 · exact le_min
    (min_le_min (Nat.add_le_add hf (min_le_min le_rfl hf)) le_rfl)
    (min_le_min (Nat.add_le_add le_rfl (min_le_min he le_rfl))
     (min_le_min (Nat.mul_le_mul_left _ hv) (Nat.add_le_add hv (min_le_min he le_rfl))))
 · let x:=min (coinCount e G c v) (coinCount E f c V)
   have h₁:x≤min (2*v) (v+min e c):=(min_le_left _ _).trans (min_le_right _ _)
   have h₂:x≤f+min E f:=(min_le_right _ _).trans (min_le_left _ _)
   have h₃:x≤v+c:=h₁.trans ((min_le_right _ _).trans (Nat.add_le_add le_rfl (min_le_right _ _)))
   apply le_min _ h₁
   change x≤f+min e f
   omega
theorem capMeet(he:e≤E)(hf:f≤G)(hv:v≤V)(ht:v+c≤2*e+1)(a b s:ℕ):
  capGain a b c s e f v=min (capGain a b c s e G v) (capGain a b c s E f V):=by
 rw[capDisplay,capDisplay,capDisplay]
 have h₁:gain a b c s (min e f)=min (gain a b c s (min e G)) (gain a b c s (min E f)):=by
  have h₂:=gainIncrease (show min e f≤ min e G by omega) a b c s
  have h₃:=gainIncrease (show min e f≤ min E f by omega) a b c s
  rcases (show min e f=min e G∨min e f=min E f by omega) with h|h
  · rw[h] at h₃ ⊢
    exact(Nat.min_eq_left h₃).symm
  · rw[h] at h₂ ⊢
    exact(Nat.min_eq_right h₂).symm
 rw[h₁,coinMeet he hf hv ht,paidMeet]
 omega
end Aster71.Tickets.Fourth
noncomputable section
namespace Aster71.Bevel.Tilt.Mix
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
structure Cuts where
 z:ℕ
 zBound:ℕ
 p:ℕ
 P:ℕ
 r:ℕ
 R:ℕ
 hz:z≤zBound
 hp:p≤P
 hr:r≤R
 hc:r≤2*z+1
def first(cutFrame:Cuts)(c d:ℕ):=d≤cutFrame.z∧c+2*d≤cutFrame.r
def second(cutFrame:Cuts)(c d:ℕ):=c+d≤cutFrame.p
def pass(cutFrame:Cuts)(c d:ℕ):=
 d≤cutFrame.zBound∧c+d≤cutFrame.P∧c+2*d≤cutFrame.R∧(first cutFrame c d∨second cutFrame c d)
def fee(w:ℕ)(cutFrame:Cuts)(m a b c d:ℕ):=
 let A:=Tickets.Fourth.fee w cutFrame.z cutFrame.P cutFrame.r m a b c d
 let B:=Tickets.Fourth.fee w cutFrame.zBound cutFrame.p cutFrame.R m a b c d
 if first cutFrame c d then if second cutFrame c d then min A B else A else B
variable{a b c d w m h i j l n p q r:ℕ}{cutFrame:Cuts}
theorem winner(hp:pass cutFrame c d)(w m a b:ℕ):
  ∃z p r,d≤z∧c+d≤p∧c+2*d≤r ∧
   fee w cutFrame m a b c d=Tickets.Fourth.fee w z p r m a b c d ∧
   ∀c' d',d'≤z→c'+d'≤p→c'+2*d'≤r→pass cutFrame c' d':=by
 have ha:∀c' d',d'≤cutFrame.z→c'+d'≤cutFrame.P→c'+2*d'≤cutFrame.r→pass cutFrame c' d':=
  fun _ _ hd hc hr=>⟨Nat.le_trans hd cutFrame.hz,hc,Nat.le_trans hr cutFrame.hr,Or.inl ⟨hd,hr⟩⟩
 have hb:∀c' d',d'≤cutFrame.zBound→c'+d'≤cutFrame.p→c'+2*d'≤cutFrame.R→pass cutFrame c' d':=
  fun _ _ hd hc hr=>⟨hd,Nat.le_trans hc cutFrame.hp,hr,Or.inr hc⟩
 obtain⟨hd,hp,hr,h⟩:=hp
 by_cases hf:first cutFrame c d
 · by_cases hs:second cutFrame c d
   · rcases min_choice (Tickets.Fourth.fee w cutFrame.z cutFrame.P cutFrame.r m a b c d)
       (Tickets.Fourth.fee w cutFrame.zBound cutFrame.p cutFrame.R m a b c d) with he|he
     · exact⟨cutFrame.z,cutFrame.P,cutFrame.r,hf.1,hp,hf.2,by simp only[fee,ite_eq_left hf,ite_eq_left hs,he],ha⟩
     · exact⟨cutFrame.zBound,cutFrame.p,cutFrame.R,hd,hs,hr,by simp only[fee,ite_eq_left hf,ite_eq_left hs,he],hb⟩
   · exact⟨cutFrame.z,cutFrame.P,cutFrame.r,hf.1,hp,hf.2,by simp only[fee,ite_eq_left hf,ite_eq_right hs],ha⟩
 exact⟨cutFrame.zBound,cutFrame.p,cutFrame.R,hd,h.resolve_left hf,hr,by simp only[fee,ite_eq_right hf],hb⟩
theorem reduce{K R:Type*} [Field K][CommRing R][Algebra K R]
  {J:Jet R}{S:Submodule K R}(hp:J.Hit)
  (hz:∀v,J.t^m∣v→v∈S)
  (hs:∀h a b c d,b+2*c+3*d≤w→pass cutFrame c d→h<fee w cutFrame m a b c d →
   J.raw h a b c d∈S)
  (hw:b+2*c+3*d≤w)(hc:pass cutFrame c d):J.raw h a b c d∈S:=by
 suffices ∀i j h a b c d,b+2*c+3*d≤w→pass cutFrame c d→w-(b+2*c+3*d)< i→w-(c+2*d)<j →
   J.raw h a b c d∈S from this (w+1) (w+1) _ _ _ _ _ hw hc (by omega) (by omega)
 intro i
 induction i with
 | zero=>intros;omega
 | succ i ih=>
  intro j
  induction j with
  | zero=>intros;omega
  | succ j jh=>
   intro h a b c d h₁ h₂ h₃ h₄
   by_cases hh:h<fee w cutFrame m a b c d
   · exact hs _ _ _ _ _ h₁ h₂ hh
   obtain⟨z,p,r,hd,hct,hcp,he,hn⟩:=winner h₂ w m a b
   rw[he] at hh
   apply Tickets.Fourth.exchange hp h₁ hd hct hcp (le_of_not_gt hh) hz
   intro h' a' b' c' d' h₅ h₆ h₇ h₈ hct2 hcp2
   have hu:=hn c' d' h₈ hct2 hcp2
   by_cases h₉:b+2*c+3*d=b'+2*c'+3*d'
   · exact jh _ _ _ _ _ h₆ hu (by omega) (by omega)
   exact ih (w+1) _ _ _ _ _ h₆ hu (by omega) (by omega)
def tiles(n w:ℕ)(cutFrame:Cuts)(L:ℕ):=
 (Tilt.tiles n w cutFrame.zBound cutFrame.P cutFrame.R L).filter fun x=>first cutFrame (x 2) (x 3)∨second cutFrame (x 2) (x 3)
theorem tile{x:Shape}{L:ℕ}:x∈tiles n w cutFrame L↔
  x.degree≤n∧ord x≤w∧pass cutFrame (x 2) (x 3)∧x.degree+(x 1+x 2+x 3)≤L:=by
 rw[tiles,mem_filter,Tilt.tile,pass]
 tauto
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{L:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def charge(w:ℕ)(cutFrame:Cuts)(L m:ℕ)(x:Shape):=
 let i:=offset L x.degree
 fee w cutFrame (m-i) (x 0-i) (x 1) (x 2) (x 3)
def bill(n w:ℕ)(cutFrame:Cuts)(L m:ℕ):= ∑x∈tiles n w cutFrame L,charge w cutFrame L m x
def keys(n w:ℕ)(cutFrame:Cuts)(L m:ℕ):=(tiles n w cutFrame L).sigma (fun x=>range (charge w cutFrame L m x))
theorem keys_card(m:ℕ):(keys n w cutFrame L m).card=bill n w cutFrame L m:=by
 simp[keys,card_sigma,bill]
def targets(α:k)(n w:ℕ)(cutFrame:Cuts)(L m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys n w cutFrame L m)=>col α m j.val.1 j.val.2)
instance finite_targets:Module.Finite k (targets α n w cutFrame L m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem targets_bound(α:k)(m:ℕ):
  finrank k (targets α n w cutFrame L m)≤bill n w cutFrame L m:=by
 rw[targets,←keys_card,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem key_mem(hx:x∈tiles n w cutFrame L)(hi:i<charge w cutFrame L m x)(α:k):
  col α m x i∈targets α n w cutFrame L m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem raw_tile(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hc:pass cutFrame c d)(htop:a+b+c+d+(b+c+d)≤L):project α m ((unitJet α).raw h a b c d)∈targets α n w cutFrame L m:=by
 let q:=a+b+c+d
 let i:=offset L q
 have hi:i≤a:=by
  unfold i offset q
  omega
 let J:=unitJet α
 let U:=(targets α n w cutFrame L m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α n w cutFrame L m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[project_zero]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
   change lineX α^m∣ _ at hh
   rw[lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤w→pass cutFrame c d →
   h<fee w cutFrame (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hc hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α n w cutFrame L m
  rw[raw,homogeneousComponent_of_mem (raw_hom ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
    · have he':i+a+b+c+d+(b+c+d)≤L:=by
       have hi':i=2*q-L:=rfl
       omega
      have hq:q≤n:=ha
      rw[deg_eq,ord_eq]
      exact⟨show i+a+b+c+d≤n by omega,hw,hc,he'⟩
    rw[charge,deg_eq]
    change h<fee w cutFrame (m-offset L (i+a+b+c+d)) (i+a-offset L (i+a+b+c+d)) b c d
    rw[heq,show offset L q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=reduce (h:=h) (a:=a-i) (contact α) hz hs hw hc
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α n w cutFrame L m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (raw_hom ..)] at hh
theorem raw_times(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hc:pass cutFrame c d)(htop:a+b+c+d+(b+c+d)≤L)(P:Polynomial k):
  project α m (cc P*(unitJet α).raw h a b c d)∈targets α n w cutFrame L m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←inner_smul,map_smul]
  exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hc htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:Form k):Q*cc Polynomial.X*(unitJet α).raw h a b c d =
    Q*(unitJet α).raw (h+1) a b c d+α•(Q*(unitJet α).raw h a b c d):=by
   rw[raw_succ,inner_smul,lineX,localX,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem shifted_times(α β:k)(m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hc:pass cutFrame c d)(htop:a+b+c+d+(b+c+d)≤L)(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α n w cutFrame L m:=by
 rw[add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=raw_times (L:=L) α 0 m (a:=i) (by omega:i+b+c+d≤n) hw hc
  (by omega)
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[unitJet,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem mono_tile(α β:k)(m:ℕ)(hx:x∈tiles n w cutFrame L)(P:Polynomial k):
  channel α β m (monomial x P)∈targets α n w cutFrame L m:=by
 obtain⟨ha,hw,hc,htop⟩:=tile.mp hx
 rw[deg_eq] at ha
 rw[ord_eq] at hw
 rw[deg_eq] at htop
 change project α m (tube α β (monomial x P))∈_
 rw[mono_eq]
 simp only[map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
 have ht:=shifted_times α β m ha hw hc htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+lead α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
/-- Pay the fourth cap and the slope on the same monomial. -/
def volume(a w:ℕ)(cutFrame:Cuts)(L d n:ℕ):=
 ∑x∈tiles a w cutFrame L,(n-d*x.degree)
theorem firstCut(n w:ℕ)(cutFrame:Cuts)(L:ℕ):
  Tilt.tiles n w cutFrame.z cutFrame.P cutFrame.r L =
  (Tilt.tiles n w cutFrame.zBound cutFrame.P cutFrame.R L).filter fun x=>first cutFrame (x 2) (x 3):=by
 ext x
 rw[Tilt.tile,mem_filter,Tilt.tile,first]
 have hz:=cutFrame.hz
 have hr:=cutFrame.hr
 omega
theorem secondCut(n w:ℕ)(cutFrame:Cuts)(L:ℕ):
  Tilt.tiles n w cutFrame.zBound cutFrame.p cutFrame.R L =
  (Tilt.tiles n w cutFrame.zBound cutFrame.P cutFrame.R L).filter fun x=>second cutFrame (x 2) (x 3):=by
 ext x
 rw[Tilt.tile,mem_filter,Tilt.tile,second]
 have hp:=cutFrame.hp
 omega
theorem commonCut(n w:ℕ)(cutFrame:Cuts)(L:ℕ):
  Tilt.tiles n w cutFrame.z cutFrame.p cutFrame.r L =
  (Tilt.tiles n w cutFrame.zBound cutFrame.P cutFrame.R L).filter fun x=>first cutFrame (x 2) (x 3)∧second cutFrame (x 2) (x 3):=by
 ext x
 rw[Tilt.tile,mem_filter,Tilt.tile,first,second]
 have hz:=cutFrame.hz
 have hr:=cutFrame.hr
 have hp:=cutFrame.hp
 omega
theorem atomCharge{x:Shape}(hf:first cutFrame (x 2) (x 3))(hs:second cutFrame (x 2) (x 3))
  (w L m:ℕ):
  charge w cutFrame L m x+Tilt.charge w cutFrame.z cutFrame.p cutFrame.r L m x =
   Tilt.charge w cutFrame.z cutFrame.P cutFrame.r L m x+Tilt.charge w cutFrame.zBound cutFrame.p cutFrame.R L m x:=by
 have hz:=cutFrame.hz
 have hp:=cutFrame.hp
 have hr:=cutFrame.hr
 have hc:=cutFrame.hc
 have hd:=hf.1
 have hb:=hf.2
 have he:=Tickets.Fourth.capMeet
  (by omega:cutFrame.z-x 3≤cutFrame.zBound-x 3)
  (by omega:cutFrame.p-(x 2+x 3)≤cutFrame.P-(x 2+x 3))
  (by omega:cutFrame.r-(x 2+2*x 3)≤cutFrame.R-(x 2+2*x 3))
  (by omega:cutFrame.r-(x 2+2*x 3)+x 2≤2*(cutFrame.z-x 3)+1)
  (x 0-offset L x.degree) (x 1) (w-(x 1+2*x 2+3*x 3))
 simp only[charge,fee,ite_eq_left hf,ite_eq_left hs,Tilt.charge,Tickets.Fourth.fee,Tickets.Fourth.saved,he]
 omega
theorem billSplit(n w:ℕ)(cutFrame:Cuts)(L m:ℕ):
  bill n w cutFrame L m+Tilt.bill n w cutFrame.z cutFrame.p cutFrame.r L m =
   Tilt.bill n w cutFrame.z cutFrame.P cutFrame.r L m+Tilt.bill n w cutFrame.zBound cutFrame.p cutFrame.R L m:=by
 unfold bill Tilt.bill
 rw[tiles,firstCut n w cutFrame L,secondCut n w cutFrame L,commonCut n w cutFrame L]
 simp only[sum_filter,←sum_add_distrib]
 refine sum_congr rfl fun x _=> ?_
 by_cases hf:first cutFrame (x 2) (x 3)
 · by_cases hs:second cutFrame (x 2) (x 3)
   · simpa only[hf,hs,true_or,true_and,if_true] using atomCharge hf hs w L m
   · simp[hf,hs,charge,fee,Tilt.charge]
 · by_cases hs:second cutFrame (x 2) (x 3)
   · simp[hf,hs,charge,fee,Tilt.charge]
   · simp[hf,hs]
theorem volumeSplit(n w:ℕ)(cutFrame:Cuts)(L d H:ℕ):
  volume n w cutFrame L d H+Tilt.volume n w cutFrame.z cutFrame.p cutFrame.r L d H =
   Tilt.volume n w cutFrame.z cutFrame.P cutFrame.r L d H+Tilt.volume n w cutFrame.zBound cutFrame.p cutFrame.R L d H:=by
 unfold volume Tilt.volume
 rw[tiles,firstCut n w cutFrame L,secondCut n w cutFrame L,commonCut n w cutFrame L]
 simp only[sum_filter,←sum_add_distrib]
 refine sum_congr rfl fun x _=> ?_
 by_cases hf:first cutFrame (x 2) (x 3)<;>by_cases hs:second cutFrame (x 2) (x 3)<;>simp[hf,hs]
theorem splitSolve{a b c d e:ℕ}(h:a+b=c+d)(he:c+d=e+b):a=e:=
 Nat.add_right_cancel (h.trans he)
variable{ι:Type}{C N:ℕ}
def facetCollect(k:Type)[Field k](a w:ℕ)(cutFrame:Cuts)(L d n:ℕ):=
 seriesSpace k (tiles a w cutFrame L) (fun x=>n-d*x.degree)
instance facetFinite:Module.Finite k (facetCollect k a w cutFrame L d n):=space_finite
theorem facetPhysical(hz:cutFrame.zBound≤l):
  facetCollect k a w cutFrame L d n≤Contact.physical k a w l d n:=by
 intro F hF
 apply series_mem.mpr
 intro x hx
 obtain⟨ha,hb⟩:=series_mem.mp hF x hx
 obtain⟨hd,hw,h₃,_⟩:=tile.mp ha
 exact⟨Contact.entry.mpr ⟨hd,hw,h₃.1.trans hz⟩,hb⟩
theorem facetMapped(α β:k)(a w:ℕ)(cutFrame:Cuts)(L m d n:ℕ):
  (facetCollect k a w cutFrame L d n).map (channel α β m)≤targets α a w cutFrame L m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>mono_tile α β m (series_mem.mp hF x hx).1 _
theorem facetEstimate[Fintype ι](pin msg:ι→k)(hz:cutFrame.zBound≤l)
  (a w L m d n:ℕ):
  volume a w cutFrame L d n≤Fintype.card ι*bill a w cutFrame L m +
   finrank k (vault pin msg m a w l d n):=by
 rw[show volume a w cutFrame L d n=finrank k (facetCollect k a w cutFrame L d n)
  from (series_dim ..).symm]
 refine(simultaneous (P:=fun i=>Image (pin i) m) (V:=facetCollect k a w cutFrame L d n)
  (W:=vault pin msg m a w l d n) (fun i=>channel (pin i) (msg i) m)
  (fun _ hF he=>mem_vault.mpr
   ⟨facetPhysical hz hF,fun i=>channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (facetMapped ..)).trans (targets_bound ..)
theorem facetBound[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144)
  (hz:cutFrame.zBound≤l)(hb:bill a w cutFrame L m=c)(hv:volume a w cutFrame L d n=C)
  (hu:262144*c+N≤C):
  N≤finrank k (vault pin msg m a w l d n):=by
 have h:=facetEstimate pin msg hz a w L m d n
 rw[hi,hb,hv] at h
 omega
end Aster71.Bevel.Tilt.Mix
end
end
section
noncomputable section
namespace Aster71.Bevel.Tilt.Mix
open Aster71.Contact Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
def cutRidge:Cuts:=⟨35,40,59,64,71,81,by decide,by decide,by decide,by decide⟩
theorem RidgeVolumeA:Tilt.volume 335 145 35 64 71 421 132178 (249*178286-0)=405371547893188:=
 facetVolume Dp Dp Dp Kq
theorem RidgeVolumeB:Tilt.volume 335 145 40 59 81 421 132178 (249*178286-0)=424355850779236:=
 facetVolume Dp Dp Dp Kq
theorem RidgeVolumeI:Tilt.volume 335 145 35 59 71 421 132178 (249*178286-0)=401209276883098:=
 facetVolume Dp Dp Dp Kq
theorem RidgeVolume:volume 335 145 cutRidge 421 132178 (249*178286-0)=428518121789326:=by
 have h:=volumeSplit 335 145 cutRidge 421 132178 (249*178286-0)
 rw[show cutRidge.z=35 from rfl,show cutRidge.zBound=40 from rfl,
  show cutRidge.p=59 from rfl,show cutRidge.P=64 from rfl,
  show cutRidge.r=71 from rfl,show cutRidge.R=81 from rfl,
  RidgeVolumeA,RidgeVolumeB,RidgeVolumeI] at h
 exact splitSolve h Kq
theorem ne7I:Tilt.bill 335 145 35 64 71 421 249=1547058741:=by
 have hg:Guards 335 145 35 64 71 59 249:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 335 145 35 64 71 249:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=1547058741) (C:=88489549) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 335+145-59=421 from rfl] at hbill
 exact hbill
theorem ne7J:Tilt.bill 335 145 40 59 81 421 249=1618964205:=by
 have hg:Guards 335 145 40 59 81 59 249:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 335 145 40 59 81 249:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=1618964205) (C:=21254545) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 335+145-59=421 from rfl] at hbill
 exact hbill
theorem ne7K:Tilt.bill 335 145 35 59 71 421 249=1531381520:=by
 have hg:Guards 335 145 35 59 71 59 249:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 335 145 35 59 71 249:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=1531381520) (C:=81110788) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 335+145-59=421 from rfl] at hbill
 exact hbill
theorem nc0y:bill 335 145 cutRidge 421 249=1634641426:=by
 have h:=billSplit 335 145 cutRidge 421 249
 rw[show cutRidge.z=35 from rfl,show cutRidge.zBound=40 from rfl,
  show cutRidge.p=59 from rfl,show cutRidge.P=64 from rfl,
  show cutRidge.r=71 from rfl,show cutRidge.R=81 from rfl,
  ne7I,ne7J,ne7K] at h
 exact splitSolve h Kq
theorem rankRidge[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144):
  6679811982≤finrank k (vault pin msg 249 335 145 145 132178 (249*178286)):=
 facetBound (cutFrame:=cutRidge) pin msg hi Dp nc0y RidgeVolume Kq
end Aster71.Bevel.Tilt.Mix
end
end
section
noncomputable section
namespace Aster71.Bevel.Tilt.Mix
open Aster71.Contact Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
def cutSeed:Cuts:=⟨26,30,46,49,52,61,by decide,by decide,by decide,by decide⟩
theorem SeedVolumeA:Tilt.volume 251 109 26 49 52 314 131994 (186*178286-0)=96859440996468:=
 facetVolume Dp Dp Dp Kq
theorem SeedVolumeB:Tilt.volume 251 109 30 46 61 314 131994 (186*178286-0)=103785138071208:=
 facetVolume Dp Dp Dp Kq
theorem SeedVolumeI:Tilt.volume 251 109 26 46 52 314 131994 (186*178286-0)=96384847481256:=
 facetVolume Dp Dp Dp Kq
theorem SeedVolume:volume 251 109 cutSeed 314 131994 (186*178286-0)=104259731586420:=by
 have h:=volumeSplit 251 109 cutSeed 314 131994 (186*178286-0)
 rw[show cutSeed.z=26 from rfl,show cutSeed.zBound=30 from rfl,
  show cutSeed.p=46 from rfl,show cutSeed.P=49 from rfl,
  show cutSeed.r=52 from rfl,show cutSeed.R=61 from rfl,
  SeedVolumeA,SeedVolumeB,SeedVolumeI] at h
 exact splitSolve h Kq
theorem ne7Y:Tilt.bill 251 109 26 49 52 314 186=369612185:=by
 have hg:Guards 251 109 26 49 52 46 186:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 251 109 26 49 52 186:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=369612185) (C:=26936806) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 251+109-46=314 from rfl] at hbill
 exact hbill
theorem ne7Z:Tilt.bill 251 109 30 46 61 314 186=395770736:=by
 have hg:Guards 251 109 30 46 61 46 186:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 251 109 30 46 61 186:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=395770736) (C:=4967606) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 251+109-46=314 from rfl] at hbill
 exact hbill
theorem ne70:Tilt.bill 251 109 26 46 52 314 186=367816583:=by
 have hg:Guards 251 109 26 46 52 46 186:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 251 109 26 46 52 186:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=367816583) (C:=25535925) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 251+109-46=314 from rfl] at hbill
 exact hbill
theorem ne7X:bill 251 109 cutSeed 314 186=397566338:=by
 have h:=billSplit 251 109 cutSeed 314 186
 rw[show cutSeed.z=26 from rfl,show cutSeed.zBound=30 from rfl,
  show cutSeed.p=46 from rfl,show cutSeed.P=49 from rfl,
  show cutSeed.r=52 from rfl,show cutSeed.R=61 from rfl,
  ne7Y,ne7Z,ne70] at h
 exact splitSolve h Kq
def cutLeft:Cuts:=⟨21,24,36,39,42,49,by decide,by decide,by decide,by decide⟩
theorem LeftVolumeA:Tilt.volume 198 87 21 39 42 249 131994 (147*178286-0)=31658701437030:=
 facetVolume Dp Dp Dp Kq
theorem LeftVolumeB:Tilt.volume 198 87 24 36 49 249 131994 (147*178286-0)=33554543563248:=
 facetVolume Dp Dp Dp Kq
theorem LeftVolumeI:Tilt.volume 198 87 21 36 42 249 131994 (147*178286-0)=31411269814242:=
 facetVolume Dp Dp Dp Kq
theorem LeftVolume:volume 198 87 cutLeft 249 131994 (147*178286-0)=33801975186036:=by
 have h:=volumeSplit 198 87 cutLeft 249 131994 (147*178286-0)
 rw[show cutLeft.z=21 from rfl,show cutLeft.zBound=24 from rfl,
  show cutLeft.p=36 from rfl,show cutLeft.P=39 from rfl,
  show cutLeft.r=42 from rfl,show cutLeft.R=49 from rfl,
  LeftVolumeA,LeftVolumeB,LeftVolumeI] at h
 exact splitSolve h Kq
theorem ne7z:Tilt.bill 198 87 21 39 42 249 147=121007357:=by
 have hg:Guards 198 87 21 39 42 36 147:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 198 87 21 39 42 147:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=121007357) (C:=7952705) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 198+87-36=249 from rfl] at hbill
 exact hbill
theorem ne7A:Tilt.bill 198 87 24 36 49 249 147=128181475:=by
 have hg:Guards 198 87 24 36 49 36 147:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 198 87 24 36 49 147:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=128181475) (C:=1416453) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 198+87-36=249 from rfl] at hbill
 exact hbill
theorem ne7B:Tilt.bill 198 87 21 36 42 249 147=120071440:=by
 have hg:Guards 198 87 21 36 42 36 147:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 198 87 21 36 42 147:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=120071440) (C:=7403474) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 198+87-36=249 from rfl] at hbill
 exact hbill
theorem ne7y:bill 198 87 cutLeft 249 147=129117392:=by
 have h:=billSplit 198 87 cutLeft 249 147
 rw[show cutLeft.z=21 from rfl,show cutLeft.zBound=24 from rfl,
  show cutLeft.p=36 from rfl,show cutLeft.P=39 from rfl,
  show cutLeft.r=42 from rfl,show cutLeft.R=49 from rfl,
  ne7z,ne7A,ne7B] at h
 exact splitSolve h Kq
def cutRight:Cuts:=⟨20,23,35,38,40,47,by decide,by decide,by decide,by decide⟩
theorem RightVolumeA:Tilt.volume 197 84 20 38 40 247 131994 (147*178286-131994)=28495935648060:=
 facetVolume Dp Dp Dp Kq
theorem RightVolumeB:Tilt.volume 197 84 23 35 47 247 131994 (147*178286-131994)=30449297823786:=
 facetVolume Dp Dp Dp Kq
theorem RightVolumeI:Tilt.volume 197 84 20 35 40 247 131994 (147*178286-131994)=28306024074780:=
 facetVolume Dp Dp Dp Kq
theorem RightVolume:volume 197 84 cutRight 247 131994 (147*178286-131994)=30639209397066:=by
 have h:=volumeSplit 197 84 cutRight 247 131994 (147*178286-131994)
 rw[show cutRight.z=20 from rfl,show cutRight.zBound=23 from rfl,
  show cutRight.p=35 from rfl,show cutRight.P=38 from rfl,
  show cutRight.r=40 from rfl,show cutRight.R=47 from rfl,
  RightVolumeA,RightVolumeB,RightVolumeI] at h
 exact splitSolve h Kq
theorem ne7U:Tilt.bill 197 84 20 38 40 247 147=110275454:=by
 have hg:Guards 197 84 20 38 40 34 147:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 20 38 40 147:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=110275454) (C:=8053745) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem ne7V:Tilt.bill 197 84 23 35 47 247 147=117763182:=by
 have hg:Guards 197 84 23 35 47 34 147:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 23 35 47 147:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=117763182) (C:=1433879) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem ne7W:Tilt.bill 197 84 20 35 40 247 147=109547381:=by
 have hg:Guards 197 84 20 35 40 34 147:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 20 35 40 147:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=109547381) (C:=7498364) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem ne7T:bill 197 84 cutRight 247 147=118491255:=by
 have h:=billSplit 197 84 cutRight 247 147
 rw[show cutRight.z=20 from rfl,show cutRight.zBound=23 from rfl,
  show cutRight.p=35 from rfl,show cutRight.P=38 from rfl,
  show cutRight.r=40 from rfl,show cutRight.R=47 from rfl,
  ne7U,ne7V,ne7W] at h
 exact splitSolve h Kq
theorem ne7Q:Tilt.bill 197 84 20 38 40 247 143=103121953:=by
 have hg:Guards 197 84 20 38 40 34 143:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 20 38 40 143:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=103121953) (C:=7527315) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem ne7R:Tilt.bill 197 84 23 35 47 247 143=110120955:=by
 have hg:Guards 197 84 23 35 47 34 143:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 23 35 47 143:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=110120955) (C:=1342099) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem ne7S:Tilt.bill 197 84 20 35 40 247 143=102442666:=by
 have hg:Guards 197 84 20 35 40 34 143:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 20 35 40 143:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=102442666) (C:=7008184) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem ne7P:bill 197 84 cutRight 247 143=110800242:=by
 have h:=billSplit 197 84 cutRight 247 143
 rw[show cutRight.z=20 from rfl,show cutRight.zBound=23 from rfl,
  show cutRight.p=35 from rfl,show cutRight.P=38 from rfl,
  show cutRight.r=40 from rfl,show cutRight.R=47 from rfl,
  ne7Q,ne7R,ne7S] at h
 exact splitSolve h Kq
theorem ne7M:Tilt.bill 197 84 20 38 40 247 142=101374147:=by
 have hg:Guards 197 84 20 38 40 34 142:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 20 38 40 142:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=101374147) (C:=7398675) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem ne7N:Tilt.bill 197 84 23 35 47 247 142=108253685:=by
 have hg:Guards 197 84 23 35 47 34 142:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 23 35 47 142:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=108253685) (C:=1319659) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem ne7O:Tilt.bill 197 84 20 35 40 247 142=100706764:=by
 have hg:Guards 197 84 20 35 40 34 142:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 20 35 40 142:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=100706764) (C:=6888394) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem ne7L:bill 197 84 cutRight 247 142=108921068:=by
 have h:=billSplit 197 84 cutRight 247 142
 rw[show cutRight.z=20 from rfl,show cutRight.zBound=23 from rfl,
  show cutRight.p=35 from rfl,show cutRight.P=38 from rfl,
  show cutRight.r=40 from rfl,show cutRight.R=47 from rfl,
  ne7M,ne7N,ne7O] at h
 exact splitSolve h Kq
end Aster71.Bevel.Tilt.Mix
end
end
section
noncomputable section
namespace Aster71.Bevel.Tilt.Mix
open Aster71.Contact Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
def cuttowerLarge:Cuts:=⟨15903,18369,25880,28475,31807,36738,by decide,by decide,by decide,by decide⟩
theorem towerLargeVolumeA:Tilt.volume 144500 63000 15903 28475 31807 182707 131994 (107381*178286-0)=5836441958866051346472517922:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.largeA
theorem towerLargeVolumeB:Tilt.volume 144500 63000 18369 25880 36738 182707 131994 (107381*178286-0)=6071512448785760187642759288:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.largeB
theorem towerLargeVolumeI:Tilt.volume 144500 63000 15903 25880 31807 182707 131994 (107381*178286-0)=5768585383571382717472069082:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.largeI
theorem towerLargeVolume:volume 144500 63000 cuttowerLarge 182707 131994 (107381*178286-0)=6139369024080428816643208128:=by
 have h:=volumeSplit 144500 63000 cuttowerLarge 182707 131994 (107381*178286-0)
 rw[show cuttowerLarge.z=15903 from rfl,show cuttowerLarge.zBound=18369 from rfl,
  show cuttowerLarge.p=25880 from rfl,show cuttowerLarge.P=28475 from rfl,
  show cuttowerLarge.r=31807 from rfl,show cuttowerLarge.R=36738 from rfl,
  towerLargeVolumeA,towerLargeVolumeB,towerLargeVolumeI] at h
 exact splitSolve h Kq
theorem nC5u:Tilt.bill 144500 63000 15903 28475 31807 182707 107381=22114896379218127456188:=by
 have hg:Guards 144500 63000 15903 28475 31807 24793 107381:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 144500 63000 15903 28475 31807 107381:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=22114896379218127456188) (C:=1052858947312679106886) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 144500+63000-24793=182707 from rfl] at hbill
 exact hbill
theorem nC5v:Tilt.bill 144500 63000 18369 25880 36738 182707 107381=23002916918616683579814:=by
 have hg:Guards 144500 63000 18369 25880 36738 24793 107381:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 144500 63000 18369 25880 36738 107381:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=23002916918616683579814) (C:=153568491231763326542) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 144500+63000-24793=182707 from rfl] at hbill
 exact hbill
theorem nC5w:Tilt.bill 144500 63000 15903 25880 31807 182707 107381=21859941655079761102779:=by
 have hg:Guards 144500 63000 15903 25880 31807 24793 107381:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 144500 63000 15903 25880 31807 107381:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=21859941655079761102779) (C:=978093507662679568622) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 144500+63000-24793=182707 from rfl] at hbill
 exact hbill
theorem nez1:bill 144500 63000 cuttowerLarge 182707 107381=23257871642755049933223:=by
 have h:=billSplit 144500 63000 cuttowerLarge 182707 107381
 rw[show cuttowerLarge.z=15903 from rfl,show cuttowerLarge.zBound=18369 from rfl,
  show cuttowerLarge.p=25880 from rfl,show cuttowerLarge.P=28475 from rfl,
  show cuttowerLarge.r=31807 from rfl,show cuttowerLarge.R=36738 from rfl,
  nC5u,nC5v,nC5w] at h
 exact splitSolve h Kq
theorem towerLarge[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144):
  42457520162049006948398016≤finrank k (vault pin msg 107381 144500 63000 63000 131994 (107381*178286)):=
 facetBound (cutFrame:=cuttowerLarge) pin msg hi Dp nez1 towerLargeVolume Kq
def cuttowerSmall:Cuts:=⟨840,955,1320,1481,1680,1910,by decide,by decide,by decide,by decide⟩
theorem towerSmallVolumeA:Tilt.volume 7619 3284 840 1481 1680 9622 131994 (5656*178286-0)=2329376253944866380730:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.smallA
theorem towerSmallVolumeB:Tilt.volume 7619 3284 955 1320 1910 9622 131994 (5656*178286-0)=2390911424005465012622:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.smallB
theorem towerSmallVolumeI:Tilt.volume 7619 3284 840 1320 1680 9622 131994 (5656*178286-0)=2290539501271948047310:=
 Tilt.SharedMoments.volume_eq Dp Dp Dp Tilt.SharedMoments.smallI
theorem towerSmallVolume:volume 7619 3284 cuttowerSmall 9622 131994 (5656*178286-0)=2429748176678383346042:=by
 have h:=volumeSplit 7619 3284 cuttowerSmall 9622 131994 (5656*178286-0)
 rw[show cuttowerSmall.z=840 from rfl,show cuttowerSmall.zBound=955 from rfl,
  show cuttowerSmall.p=1320 from rfl,show cuttowerSmall.P=1481 from rfl,
  show cuttowerSmall.r=1680 from rfl,show cuttowerSmall.R=1910 from rfl,
  towerSmallVolumeA,towerSmallVolumeB,towerSmallVolumeI] at h
 exact splitSolve h Kq
theorem nC5x:Tilt.bill 7619 3284 840 1481 1680 9622 5656=8828102351078527:=by
 have hg:Guards 7619 3284 840 1481 1680 1281 5656:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 7619 3284 840 1481 1680 5656:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=8828102351078527) (C:=369548323360783) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 7619+3284-1281=9622 from rfl] at hbill
 exact hbill
theorem nC5y:Tilt.bill 7619 3284 955 1320 1910 9622 5656=9061630766044181:=by
 have hg:Guards 7619 3284 955 1320 1910 1281 5656:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 7619 3284 955 1320 1910 5656:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=9061630766044181) (C:=63934959467082) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 7619+3284-1281=9622 from rfl] at hbill
 exact hbill
theorem nC5z:Tilt.bill 7619 3284 840 1320 1680 9622 5656=8682458343698355:=by
 have hg:Guards 7619 3284 840 1320 1680 1281 5656:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 7619 3284 840 1320 1680 5656:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=facetFee (c:=8682458343698355) (C:=335543245732737) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 7619+3284-1281=9622 from rfl] at hbill
 exact hbill
theorem nez2:bill 7619 3284 cuttowerSmall 9622 5656=9207274773424353:=by
 have h:=billSplit 7619 3284 cuttowerSmall 9622 5656
 rw[show cuttowerSmall.z=840 from rfl,show cuttowerSmall.zBound=955 from rfl,
  show cuttowerSmall.p=1320 from rfl,show cuttowerSmall.P=1481 from rfl,
  show cuttowerSmall.r=1680 from rfl,show cuttowerSmall.R=1910 from rfl,
  nC5x,nC5y,nC5z] at h
 exact splitSolve h Kq
theorem towerSmall[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144):
  16116338473829753210≤finrank k (vault pin msg 5656 7619 3284 3284 131994 (5656*178286)):=
 facetBound (cutFrame:=cuttowerSmall) pin msg hi Dp nez2 towerSmallVolume Kq
end Aster71.Bevel.Tilt.Mix
end
end
