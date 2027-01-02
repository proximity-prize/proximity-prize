import ProximityPrize.SubmissionLower.OrchardCode19
import ProximityPrize.SubmissionLower.OrchardDuoPaid19
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 48000000
set_option maxRecDepth 64000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
def dGL:ℕ→ℕ
 | 6=>0x6154b2709a182d7c571b639ac1d838f2b87c9fbfeb60bd10bec888dc50122da319928e23c7b3e40e3231b92df4a17255eb2d8a980dccaa665534373a89ed44f6a27b5c12afab58a4ecb9168f7b6105bd12e4b17555
 | 7=>0x41bc20de106f0ec627631448ea2475123a891d6154b2709a182e36c73583a7b5da44f2b87c9fbfeb60bd10bec888dc50122da319928e23c7b3e40e3231b92df4a17255eb2d8a980dccaa6655332a99a8fd0dcea27b513dae0957d5ac52765c8
 | 8=>0x106f0837841bc3b189d8c4ec6276313b189d8c4ec62891d448ea2475123a891d448eb2b35c6d8e6b074f6bb489e0a2f37a7b4f3e6c9f95f0223842f4398a2723167a8ca3c70223d7b21459173c964650692ad296b5cc0026523351f9a8fcd47e86e7513d
 | 9=>0x9d420de106f0837876313b189d8c4ec6276313b189d8c5123a891d448ea2475123a891d6566b625dc6d8e6b074f6bb489e0a2f37a7b4f3e6c9f95effc181674176211bf0e6289c8c59ea328f1c088f5ec851645cf2591941a4ab4a5ad73000
 | 10=>0x3f813a841bc20de106f0ec6276313b189d8c4ec6276313b189e29d123a891d448ea2e4d17268b936566b625db12ed89772f13a499d8c6ef987963bd7c1f228fc287f92c08de0a89085e873144e462cf519478e0447af6428b22e7
 | 11=>0x7f027502daa41bc20de106f0ec6276313b189e29cf14e78a73c539e29cf14e78a745c9a2e4d17268b9345c9a2e4d9a86db0d6d86b6c35cbc4e9267631bbe61e58ef5f07c8a3f0a1fe4b023782a24213a1b370e62
 | 12=>0x40002000100008000400020001000080004000200fe01f4027502daa23d6186b910c8886444323c539e29cf14e78a73c539e29cf14e78a73c539e29d17268b9345c9a2e4d17268b9366a1b6c35b61ae5e274933b18ddf30f2c77af83e451f850ff25
 | 13=>0x1000080004000200010000800040002000100008000400020001013b809dc04ee027701f401b4c137c0ca90ca589930669a44322219110c8f14e78a73c539e29cf14e78a73c539e29cf14e8b9345c9a2e4d17268b9345c9b350db61adb0d6d86b6c35cbc4e926
 | 14=>0x200010000800040002000100008000400020001013b809dc04ee0277013b809dc04ee0277013b80dd00cbc0949061a03c7c3296264c2219110c8886478a73c539e29cf14e78a73c539e29cf14e78a73c539e29d17268b9345c9a2e4d17268b93
 | 15=>0x40002000100008000400020001013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0374032f025241894194b13260cd34669a44322219110c8f14e78a73c539e29cf14e78a73c539e29cf14e78a7
 | 16=>0x400020001013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee027701ba0197812920c34078f848243296264c19a68cd34669a334d19a68cd34669a334d
 | 17=>0x277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0374032f0252418680f1f0904853d02fbe1aca
 | 18=>0x9dc04ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277
 | 19=>0x4ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277
 | 20=>0x9dc04ee0277013b809dc04ee0277013b809dc04ee0277013b809dc04ee0277
 | _=>0
def cap(x y:ℕ):ℕ:=(dGL y >>> (17*x))%131072
def extra(x:ℕ):ℕ:=if 36≤x then 1 else 631
def step(x y d b u:ℕ):Bool:=
 let p:=cap (x+b) (y+u)
 decide (p=0∨p+d≤cap x y)
def line(y b u:ℕ):Bool:=
 let d:=dGA b u
 if d=0 then true else
  aaq.check (fun x=>step x y d b u) (49-b)
def row(y:ℕ):Bool:=
 aaq.check (fun j=>aaq.check (fun b=>line y b (j+3)) 49) (18-y)
def seed:Bool:=
 aaq.check (fun y=>aaq.check (fun x=>
   decide (dGw.rem x (y+6)→extra x≤cap x (y+6))) 49) 15
theorem dGM:seed:=by decide+kernel
theorem low:aaq.check (fun b=>decide (dGA b 3≤6973)) 49:=by decide+kernel
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
def cheap(y l:ℕ):ℕ:=if y=14 then max l 13946 else (20-y)/3*l
def cut(x y l:ℕ):ℕ:=min (cap x y) (cheap y l+extra x)
variable{α:Type}(B U:α→ℕ)(T:Finset α)
theorem small(hy:y + ∑i∈T,U i≤20)
  (ht:∀i∈T,dGQ (B i) (U i)∧dGA (B i) (U i)≤l):
  (∑i∈T,dGA (B i) (U i))≤cheap y l:=by
 classical
 have hf (i) (hi:i∈T):3≤U i:=(ht i hi).1.2.2.1
 have hs:T.card*3≤ ∑i∈T,U i:=by
  simpa only[sum_const,smul_eq_mul] using sum_le_sum hf
 have hv:(∑i∈T,dGA (B i) (U i))≤T.card*l:=by
  simpa only[sum_const,smul_eq_mul] using sum_le_sum fun i hi=>(ht i hi).2
 unfold cheap
 split
 · by_cases hc:T.card≤1
   · exact hv.trans (((Nat.mul_le_mul_right l hc).trans_eq (one_mul l)).trans (le_max_left ..))
   have he (i) (hi:i∈T):dGA (B i) (U i)≤6973:=by
    obtain⟨_,hb,hu,_⟩:=(ht i hi).1
    have hr:(T.erase i).card*3≤ ∑j∈T.erase i,U j:=by
     simpa only[sum_const,smul_eq_mul] using sum_le_sum fun j (hj:j∈T.erase i)=>
      hf _ (mem_of_mem_erase hj)
    rw[card_erase_of_mem hi] at hr
    rw[←add_sum_erase T _ hi] at hy
    have hi':U i=3:=by omega
    rw[hi']
    exact of_decide_eq_true (aaq.checked low (i:=B i) (by omega))
   have hz:(∑i∈T,dGA (B i) (U i))≤T.card*6973:=by
    simpa only[sum_const,smul_eq_mul] using sum_le_sum he
   omega
 · exact hv.trans (Nat.mul_le_mul_right l (by omega))
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
def allow(b u n:ℕ):ℕ:=
 if n≤dGz b u then 600000 else 84794+dGB b u-n
def agE(b u c v:ℕ):ℕ:=
 match dGC b u c v with
 | none=>84794
 | some (n,m)=>min (allow b u n) (allow c v m)
def part(x y l a r b u:ℕ):Bool:=
 let d:=dGA b u
 if d=0∨l<d then true else
  let p:=cut (x+b) (y+u) l
  decide (p=0∨a+d+p≤r)
def au4(x y l a r:ℕ):Bool:=
 decide (dGw.rem x y→a+extra x≤r) &&
  aaq.check (fun j=>aaq.check (fun b=>part x y l a r b (j+3)) (49-x)) (18-y)
def fit(b u c v:ℕ):Bool:=
 let x:=b+c
 let y:=u+v
 let l:=min (dGA b u) (dGA c v)
 let a:=dGA b u+dGA c v
 let p:=cut x y l
 decide (p=0∨a+p≤84794) ||
  (decide (a+p≤agE b u c v) || au4 x y l a (agE b u c v))
def band(b u v c:ℕ):Bool:=
 if (v=u∧c<b)∨3*c<v∨dGA c v=0 then true else fit b u c v
def dGy(u b:ℕ):Bool:=
 if 3*b<u∨dGA b u=0 then true else
  aaq.check (fun j=>aaq.check (band b u (j+u)) (49-b)) (21-u-u)
def run(u:ℕ):Bool:=aaq.check (dGy u) 49
def dGx:Prop:= ∀{u:ℕ},3≤u→u≤10→ run u
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
theorem dGW:run 3:=by decide+kernel
theorem dGX:run 4:=by decide+kernel
theorem dGY:run 6:=by decide+kernel
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq
variable{x y b u c v l a t:ℕ}
theorem dGN:row 6:=by decide+kernel
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
theorem adu:aaq.check (fun j=>row (j+7)) 11:=by decide+kernel
theorem rows(hl:6≤y)(hh:y≤17):row y:=by
 by_cases he:y=6
 · subst y
   exact dGN
 have h:=aaq.checked adu (i:=y-7) (by omega)
 rwa[Nat.sub_add_cancel (by omega:7≤y)] at h
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
theorem five:run 5:=by decide+kernel
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
def Rows:Prop:= ∀{y:ℕ},6≤y→y≤17→ row y
theorem last(hl:6≤y)(he:dGw.rem x y):extra x≤cap x y:=by
 obtain⟨hx,_,hy⟩:=dGF he
 have h₀:=dGM
 unfold seed at h₀
 have h₁:=aaq.checked h₀ (i:=y-6) (by omega)
 have h:=aaq.checked h₁ (i:=x) (by omega)
 have w:dGw.rem x (y-6+6)→extra x≤cap x (y-6+6):=of_decide_eq_true h
 rw[Nat.sub_add_cancel hl] at w
 exact w he
theorem add(h:Rows)(hl:6≤y)(hu:y+u≤20)(hb:x+b≤48)
  (hi:dGQ b u)(hp:0<cap (x+b) (y+u)):
  cap (x+b) (y+u)+dGA b u≤cap x y:=by
 obtain⟨_,_,hu₀,_,_,hd⟩:=hi
 have q₀:=h hl (by omega)
 unfold row at q₀
 have q₁:=aaq.checked q₀ (i:=u-3) (by omega)
 have q:=aaq.checked q₁ (i:=b) (by omega)
 rw[Nat.sub_add_cancel hu₀] at q
 unfold line at q
 simp only[ne_of_gt hd,if_false] at q
 have j:=aaq.checked q (i:=x) (by omega)
 exact(show cap (x+b) (y+u)=0∨cap (x+b) (y+u)+dGA b u≤cap x y from
  of_decide_eq_true j).resolve_left (ne_of_gt hp)
variable{α:Type}(B U:α→ℕ)(T:Finset α)
theorem bound(h:Rows)(hl:6≤y)(ht:∀i∈T,dGQ (B i) (U i))
  (he:dGw.rem (x+∑i∈T,B i) (y+∑i∈T,U i)):
  (∑i∈T,dGA (B i) (U i))+extra (x+∑i∈T,B i)≤cap x y:=by
 classical
 induction T using Finset.induction_on generalizing x y with
 | empty=>
  simp only[sum_empty,zero_add,add_zero] at *
  exact last hl he
 | @insert i T hi ih=>
  rw[sum_insert hi,sum_insert hi,←add_assoc,←add_assoc] at he
  rw[sum_insert hi,sum_insert hi,←add_assoc x]
  have hr:=ih (x:=x+B i) (y:=y+U i) (by omega)
   (fun j hj=>ht j (mem_insert_of_mem hj)) he
  obtain⟨hx,_,hy⟩:=dGF he
  have hp:0<cap (x+B i) (y+U i):=by
   unfold extra at hr
   split at hr<;>omega
  have:=add h hl (by omega:y+U i≤20) (by omega:x+B i≤48) (ht i (mem_insert_self ..)) hp
  omega
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
variable{α:Type}(B U:α→ℕ)(T:Finset α)
theorem minimal(h:Rows)(hl:6≤y)
  (ht:∀i∈T,dGQ (B i) (U i)∧dGA (B i) (U i)≤l)
  (he:dGw.rem (x+∑i∈T,B i) (y+∑i∈T,U i)):
  (∑i∈T,dGA (B i) (U i))+extra (x+∑i∈T,B i)≤cut x y l:=by
 have hd:=small B U T (dGF he).2.2 ht
 apply le_min (bound B U T h hl (fun i hi=>(ht i hi).1) he)
 exact Nat.add_le_add hd (by unfold extra;split_ifs<;>omega)
theorem dGP{r:ℕ}(h:Rows)(hl:6≤y)
  (ht:∀i∈T,dGQ (B i) (U i)∧dGA (B i) (U i)≤l)
  (he:dGw.rem (x+∑i∈T,B i) (y+∑i∈T,U i))
  (hs:au4 x y l a r):
  a+ (∑i∈T,dGA (B i) (U i))+extra (x+∑i∈T,B i)≤r:=by
 classical
 rw[au4,Bool.and_eq_true,decide_eq_true_eq] at hs
 rcases T.eq_empty_or_nonempty with hT|⟨i,hi⟩
 · subst T
   simp only[sum_empty,add_zero] at *
   exact hs.1 he
 rw[←add_sum_erase T _ hi,←add_sum_erase T (fun j=>U j) hi,←add_assoc,←add_assoc] at he
 rw[←add_sum_erase T _ hi,←add_sum_erase T (fun j=>B j) hi,←add_assoc x]
 obtain⟨hb,_,hu⟩:=dGF he
 have⟨⟨_,_,hu₁,_,_,hd⟩,hp⟩:=ht i hi
 have hc:=minimal B U (T.erase i) h (by omega)
  (fun j hj=>ht _ (mem_of_mem_erase hj)) he
 have hg:=aaq.checked hs.2 (i:=U i-3) (by omega)
 have ha:=aaq.checked hg (i:=B i) (by omega)
 rw[Nat.sub_add_cancel hu₁] at ha
 unfold part at ha
 have hn:¬ (dGA (B i) (U i)=0∨l<dGA (B i) (U i)):=by omega
 simp only[hn,if_false,decide_eq_true_eq] at ha
 unfold extra at hc ⊢
 split_ifs at hc ⊢<;>omega
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
theorem dGZ:run 7:=by decide+kernel
theorem dG5:run 8:=by decide+kernel
theorem dG6:run 9:=by decide+kernel
theorem dGV:run 10:=by decide+kernel
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
theorem fits(h:dGx)(hb:dGQ b u)(hc:dGQ c v)
  (ho:u<v∨u=v∧b≤c)(hx:b+c≤48)(hy:u+v≤20):
  fit b u c v:=by
 obtain⟨_,_,hu,_,ha,hd⟩:=hb
 obtain⟨_,_,_,_,ha₁,hd₁⟩:=hc
 have hr:=h hu (by omega)
 unfold run at hr
 have hi:=aaq.checked hr (i:=b) (by omega)
 rw[dGy,if_neg (by omega)] at hi
 have hj:=aaq.checked hi (i:=v-u) (by omega)
 have hk:=aaq.checked hj (i:=c) (by omega)
 rw[Nat.sub_add_cancel (by omega:u≤v),band,if_neg (by omega)] at hk
 exact hk
variable{α:Type}(B U:α→ℕ)(T:Finset α)
theorem aKV(h:Rows)(hl:6≤u+v)
  (ht:∀i∈T,dGQ (B i) (U i)∧dGA (B i) (U i)≤l)
  (he:dGw.rem (b+c+∑i∈T,B i) (u+v+∑i∈T,U i))
  (ha:a=dGA b u+dGA c v)(hm:l=min (dGA b u) (dGA c v))
  (hf:fit b u c v)(hs:84795≤a+(∑i∈T,dGA (B i) (U i))+extra (b+c+∑i∈T,B i)):
  a+(∑i∈T,dGA (B i) (U i))+extra (b+c+∑i∈T,B i)≤agE b u c v:=by
 have hr:=minimal B U T h hl ht he
 have hp:0<cut (b+c) (u+v) l:=by unfold extra at hr;split at hr<;>omega
 unfold fit at hf
 simp only[←ha,←hm,Bool.or_eq_true,decide_eq_true_eq] at hf
 rcases hf with h₁|h₁|h₁
 · omega
 · omega
 · exact dGP B U T h hl ht he h₁
theorem charge{n:ℕ}(hs:84795≤a+t)(ha:a+t≤allow b u n):
  n≤dGz b u∨n+a<dGB b u+(84795-t):=by
 unfold allow at ha
 split at ha<;>omega
theorem pair(hs:84795≤a+t)(ha:a+t≤agE b u c v):
  ∃n m,dGC b u c v=some (n,m) ∧
   (n≤dGz b u∨n+a<dGB b u+(84795-t)) ∧
   (m≤dGz c v∨m+a<dGB c v+(84795-t)):=by
 unfold agE at ha
 split at ha
 · omega
 · exact⟨_,_,by assumption,charge hs (le_min_iff.mp ha).1,charge hs (le_min_iff.mp ha).2⟩
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
theorem dGG:dGx:=by
 intro u hl hh
 interval_cases u
 · exact dGW
 · exact dGX
 · exact five
 · exact dGY
 · exact dGZ
 · exact dG5
 · exact dG6
 · exact dGV
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
theorem dGE:dGD:=by
 intro α B U T b u c v hb hc ho ht
 dsimp only
 intro he hw
 obtain⟨hx,_,hy⟩:=dGF he
 have h:=fits dGG hb hc ho (by omega) (by omega)
 have hl:6≤u+v:=by have:=hb.2.2.1;have hh:=hc.2.2.1;omega
 have hr:84795≤(dGA b u+dGA c v + ∑i∈T,dGA (B i) (U i)) +
   extra (b+c+∑i∈T,B i):=by
  unfold extra
  split_ifs at hw ⊢<;>omega
 have hm:=aKV B U T (@rows) hl ht he rfl rfl h hr
 have p:=pair hr hm
 have hp:84795-extra (b+c+∑i∈T,B i) =
   84164+(if 36≤b+c+∑i∈T,B i then 630 else 0):=by
  unfold extra
  split<;>rfl
 rwa[hp] at p
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:bon}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:aeH E J}
local notation "ν" => algebraMap (Polynomial k) E
open abk.agR bn6 adI.hI3 aae aeP adI.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open adI ProximityPrize.Benchmark abk.asb adI.nFt
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open aaq Raw
variable{wide:Bool}{base:bGa k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:ahI k}{W:Finset (ahI k)}
open aap
local notation "jets" => ajD E ρ f
variable{env:bGa k f (ajD E ρ f)}
  [CharP k primeK][IsAlgClosed k]
  {a₁ u₁ n₁ r₁ r₂:ℕ}{G₀:ahI k}
namespace nHJ
private theorem two{α:Type}(I:Finset α)(B U G:α→ℕ)(hc:2≤I.card):
  ∃i∈I, ∃j∈I,i≠j∧(U i<U j∨U i=U j∧B i≤B j) ∧
   ∀k∈I,k≠i→k≠j→G k≤ min (G i) (G j):=by
 obtain⟨i,hi,gi⟩:=I.exists_max_image G (card_pos.mp (by omega))
 have hc':0<(I.erase i).card:=by rw[card_erase_of_mem hi];omega
 obtain⟨j,hj,gj⟩:=(I.erase i).exists_max_image G (card_pos.mp hc')
 obtain⟨hne,hj⟩:=mem_erase.mp hj
 by_cases h:U i<U j∨U i=U j∧B i≤B j
 · refine⟨i,hi,j,hj,hne.symm,h,?_⟩
   intro k hk hki _
   exact le_min (gi _ hk) (gj _ (mem_erase.mpr ⟨hki,hk⟩))
 refine⟨j,hj,i,hi,hne,by omega,?_⟩
 intro k hk _ hki
 exact le_min (gj _ (mem_erase.mpr ⟨hki,hk⟩)) (gi _ hk)
private theorem nHK{α:Type}{I:Finset α}{i j:α}
  (hi:i∈I)(hj:j∈I)(hne:i≠j)(f:α→ℕ):
  f i+f j+(∑k∈(I.erase i).erase j,f k)= ∑k∈I,f k:=by
 rw[add_assoc,add_sum_erase _ f (mem_erase.mpr ⟨hne.symm,hj⟩),add_sum_erase _ f hi]
private theorem budget{α:Type}(I:Finset α)(F K:α→ℕ)(M:α→ℚ)(W:ℕ)
  (hl:∀i∈I,(dNi:ℚ)*F i<M i)
  (hu:∀i∈I,M i≤(dNi:ℚ)*K i)
  (hm:(dNi:ℚ) * ↑((∑i∈I,F i)+W)≤ ∑i∈I,M i):
  (∀i∈I,0<K i-F i)∧W≤(∑i∈I,(K i-F i)) ∧
  ∀i∈I, ∀n:ℕ,n≤F i∨n+(∑j∈I,(K j-F j))<K i+W →
   (dNi:ℚ)*n<M i:=by
 have ht:(0:ℚ)<dNi:=by exact_mod_cast (by decide:0<dNi)
 have hp (i) (hi:i∈I):F i<K i:=
  Nat.cast_lt.mp (lt_of_mul_lt_mul_left ((hl i hi).trans_le (hu i hi)) ht.le)
 have ha:(∑i∈I,(dNi:ℚ)*K i) =
   (dNi:ℚ) * ↑((∑i∈I,F i)+(∑i∈I,(K i-F i))):=by
  have hs:(∑i∈I,F i)+(∑i∈I,(K i-F i))= ∑i∈I,K i:=by
   rw[←sum_add_distrib]
   exact sum_congr rfl (fun i hi=>Nat.add_sub_of_le (hp i hi).le)
  rw[hs,Nat.cast_sum,Finset.mul_sum]
 refine⟨fun i hi=>Nat.sub_pos_of_lt (hp i hi),?_,?_⟩
 · have hc:=hm.trans ((sum_le_sum hu).trans_eq ha)
   exact Nat.le_of_add_le_add_left (Nat.cast_le.mp (le_of_mul_le_mul_left hc ht))
 intro i hi n hn
 rcases hn with hn|hn
 · exact(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) ht.le).trans_lt (hl i hi)
 have hd:(dNi:ℚ)*K i-M i≤ ∑j∈I,((dNi:ℚ)*K j-M j):=
  single_le_sum (f:=fun j=>(dNi:ℚ)*K j-M j)
   (fun j hj=>sub_nonneg.mpr (hu j hj)) hi
 rw[sum_sub_distrib,ha] at hd
 have he:=mul_lt_mul_of_pos_left (Nat.cast_lt (α:=ℚ) |>.mpr hn) ht
 simp only[Nat.cast_add,mul_add] at hd hm he
 linarith only[hd,hm,he]
private theorem choose(h:dGD){α:Type}(I:Finset α)(B U:α→ℕ)
  (hc:2≤I.card)(hr:dGw.rem (∑i∈I,B i) (∑i∈I,U i))
  (ha:∀i∈I,dGQ (B i) (U i))
  (hg:84164+(if 36≤ ∑i∈I,B i then 630 else 0)≤ ∑i∈I,dGA (B i) (U i)):
  ∃i∈I, ∃j∈I,i≠j∧ ∃n m,
   dGC (B i) (U i) (B j) (U j)=some (n,m) ∧
   (n≤dGz (B i) (U i)∨n+(∑k∈I,dGA (B k) (U k)) <
    dGB (B i) (U i)+(84164+(if 36≤ ∑k∈I,B k then 630 else 0))) ∧
   (m≤dGz (B j) (U j)∨m+(∑k∈I,dGA (B k) (U k)) <
    dGB (B j) (U j)+(84164+(if 36≤ ∑k∈I,B k then 630 else 0))):=by
 let G:=fun i=>dGA (B i) (U i)
 obtain⟨i,hi,j,hj,hn,hs,hg'⟩:=two I B U G hc
 have ht:∀k∈(I.erase i).erase j,
   dGQ (B k) (U k)∧G k≤ min (G i) (G j):=by
  intro k hk
  obtain⟨hj',hk⟩:=mem_erase.mp hk
  obtain⟨hi',hk⟩:=mem_erase.mp hk
  exact⟨ha _ hk,hg' _ hk hi' hj'⟩
 have hx:=h B U ((I.erase i).erase j) _ _ _ _ (ha i hi) (ha j hj) hs ht
 dsimp only at hx
 rw[nHK hi hj hn B,nHK hi hj hn U,nHK hi hj hn (fun k=>dGA (B k) (U k))] at hx
 exact⟨i,hi,j,hj,hn,hx hr hg⟩
end nHJ
theorem dGT(h:dGD)
  (hp:∀b u c v n m,dGC b u c v=some (n,m) →
   dGR b u n c v m∨atF c v m):dGI:=by
 intro k E _ _ _ _ _ _ _ _ _ ρ f F₀ env I wide M p hm d hc hr
 let B:Poly E→ℕ:=fun H=>H.totalDegree
 let U:Poly E→ℕ:=fun H=>idx H
 let F:=fun H=>dGz (B H) (U H)
 let C:=fun H=>dGB (B H) (U H)
 let W:=84164+(if 36≤nFu I then 630 else 0)
 have hdeg (H) (hh:H∈I):B H≤48∧U H≤17:=by
  obtain⟨hb,_,hu⟩:=dGF hr
  have h₁:B H≤nFu I:=single_le_sum (f:=B) (fun _ _=>Nat.zero_le _) hh
  obtain⟨H₂,hj,hne⟩:=Finset.exists_mem_ne hc H
  have h₂:U H₂≤kYI (I.erase H):=
   single_le_sum (f:=U) (fun _ _=>Nat.zero_le _) (mem_erase.mpr ⟨hne,hj⟩)
  have h₃:U H+kYI (I.erase H)=kYI I:=add_sum_erase I U hh
  have h₄:3≤U H₂:=(p.data hj (hm H₂ hj).1).low
  omega
 have hl (H) (hh:H∈I):(dNi:ℚ)*F H<M H:=by
  simpa only[F,B,U,dGz,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
   using nG7 p d hr hh
 have hu (H) (hh:H∈I):M H≤(dNi:ℚ)*C H:=by
  have ht:=p.kept hh (hm H hh) (hdeg H hh).1 (hdeg H hh).2
  exact(d.single hh).trans (by exact_mod_cast ht)
 have hw:(dNi:ℚ) * ↑((∑H∈I,F H)+W)≤ ∑H∈I,M H:=by
  have hf:(∑H∈I,F H)=114*nFu I+979*kYI I:=by
   simp only[F,dGz,B,U,nFu,kYI,sum_add_distrib,Finset.mul_sum]
  rw[hf]
  have he:=nG6 p d hr
  unfold W
  split_ifs at he ⊢<;>push_cast<;>linarith only[he]
 obtain⟨hpos,hg,hgain⟩:=nHJ.budget I F C M W hl hu hw
 have ha (H) (hh:H∈I):dGQ (B H) (U H):=by
  have hd:=p.data hh (hm H hh).1
  have ht:3≤U H:=hd.low
  have he:U H≤3*B H:=hd.aCp
  exact⟨by omega,(hdeg H hh).1,ht,(hdeg H hh).2,he,hpos H hh⟩
 obtain⟨H,hh,H₂,hj,hne,n,m,he,hn,hm'⟩:=nHJ.choose h I B U hc hr ha hg
 have hn₁:dNi*n<(gWq f.aaR (ajD E ρ f) H).card:=by
  exact_mod_cast (hgain H hh n hn).trans_le (d.single hh)
 have hm₁:dNi*m<(gWq f.aaR (ajD E ρ f) H₂).card:=by
  exact_mod_cast (hgain H₂ hj m hm').trans_le (d.single hj)
 rcases hp _ _ _ _ _ _ he with hpair|hnarrow
 · exact p.nFX hh (hm H hh) hj (hm H₂ hj) hne hn₁ hm₁ hpair
 exact hm₁.not_ge (p.narrow hj (hm H₂ hj).1 (hm H₂ hj).2 hnarrow)
end aaa.bo9
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
open adI
theorem ready(hp:∀{b u c v n m:ℕ},dGS b u c v=some (n,m)→dGR b u n c v m):
  dGI:=by
 apply dGT dGE
 intro b u c v n m h
 unfold dGC at h
 split at h
 · rename_i hs
   rcases hs with ⟨rfl,rfl,rfl,rfl⟩
   simp only[Option.some.injEq,Prod.mk.injEq] at h
   obtain⟨rfl,rfl⟩:=h
   exact .inr (.inr (bCI.bFT.mono (by decide)))
 · exact .inl (hp h)
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9.dGv
open Finset aaq aeP
variable{x y b u c v l a t:ℕ}
theorem closed:dGI:=ready (@dGJ)
theorem full:dGH:=dGK closed
end aaa.bo9.dGv
end
end
section
noncomputable section
namespace aaa.bo9
open Finset abk.Geometry abk.Protocol ProximityPrize.Benchmark
open abk.a5m abk.a5m.Orbit
theorem ncf
  {r:IRSProfile.Index→K}{g:a5j}{t:Finset K}{B V:Polynomial K}
  {F:a5j}{a:ℕ}{w:K}(ch:Chord r g t B V F a w)
  (hc:264940000000000000=t.card)
  (hm:∀z∈t,178276≤(marks r (g z)).card)
  (lo:a+891≤B.natDegree)(hi:B.natDegree≤a+1096):False:=
 nce dGv.full ch hc hm lo hi
end aaa.bo9
end
end
