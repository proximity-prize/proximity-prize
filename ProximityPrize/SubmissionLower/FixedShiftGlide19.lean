import ProximityPrize.SubmissionLower.FixedPrices19
import ProximityPrize.SubmissionLower.OrchardGround19
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tests.nab6
open Layers
variable{b u β ι lo hi n l:ℕ}{p:nab6}{wide:Bool}{E V:Extent19}
def na6i(p:nab6)(E V:Extent19)(lo hi:ℕ):Prop:=
 p.panel19 false E V lo hi∧p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
  (p.f=118023^2∨(E.b1≤251∧p.f=7766500000∧0<E.b0∧0<E.u0 ∧
   naY9 E.b0 E.u0=true))
instance:Decidable (p.na6i E V lo hi):=by unfold na6i;infer_instance
theorem na6i.ticket(hm:p.na6i E V lo hi)(he:E.has b u)(wide:Bool):
  naF7 b u p.s p.v p.f p.rate wide:=by
 obtain⟨h,hR,hS,hV,hF⟩:=hm
 obtain⟨hb,hb₁,hu,hu₁⟩:=he
 refine .inl ⟨hR,by omega,h.2.2.2.1,by omega,?_⟩
 rcases hF with hf|⟨h₁,h₂,h₃,h₄,h₅⟩
 · exact .inl hf
 refine .inr ⟨hb₁.trans h₁,h₂,.inl ?_⟩
 unfold naY9 at *
 rw[decide_eq_true_eq,nal6 (h₃.trans_le hb) (h₄.trans_le hu)]
 rw[decide_eq_true_eq,nal6 h₃ h₄] at h₅
 exact(naR7 _ _ _ _ _ _ hb hu).trans h₅
theorem na6i.sound(h:p.na6i E V lo hi)(he:E.has b u)(hv':V.has β ι)
  (hmin:0<V.b0)(wide:Bool)
  {x y m:ℚ}(hx:0≤x)(hy:0≤y)(hs₀:x+y=1)
  (hl:lo≤n)(hu:n≤hi)(hn₀:(n:ℚ)=x*lo+y*hi)
  (hnm:(n:ℚ)≤ m):
  nag3 wide b u β ι 0 0 m (x*p.left+y*p.right):=by
 refine⟨n,p.s,p.v,p.f,p.rate,p.eps,hnm,h.ticket he wide,?_⟩
 intro B l hg
 obtain⟨_,hn,hv,hs,hf,hr,her,hm,h₁,h₂,h₃,h₄⟩:=h.1
 have h₀:=face19.convex he (h₁.sound hs hx hy hs₀ hn₀) (h₂.sound hs hx hy hs₀ hn₀)
  (h₃.sound hs hx hy hs₀ hn₀) (h₄.sound hs hx hy hs₀ hn₀)
 unfold face19 at h₀
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/β≤144500/V.b0:=Nat.div_le_div_left hb hmin
 have hc:=h₀.weaken (nad6.grow hs le_rfl le_rfl hb hw)
  (nad6.grow hs le_rfl le_rfl hb' hw') (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ht:0≤(a:ℚ)/q:=by positivity
 refine⟨hn.trans_le hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · refine⟨Nat.cast_pos.mpr her,(a:ℚ)/q,ht,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (horizontalI hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact verticalI hq h₂
   rw[hg.mixed_eq,hg.mixed_eq,←nag6 hs,←nag6 hs]
   apply na2G hf hq
   have hg₁:=netM18.grow hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=netM18.grow hs he.2.1 he.2.2.2 hb' hw'
   refine le_trans ?_ hm
   change p.rate*netM18 p.v b u p.s 144503 63003*a*_≤_
   gcongr
 have hzero:nad6 p.v b u p.s 0 0=0:=by simp[nad6]
 rw[hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq,hzero,Nat.zero_add]
 intro J
 exact hc.valid
end Aster71.Tests.nab6
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:Extent19}{j g B U D n:ℕ}{t:ℚ}
structure Frugal19(j g:ℕ) (t:ℚ):Prop where
 us:3≤g
 ux:g≤3*j
 small:¬ nai8 j g
 low:((naa8*nam3 j g:ℕ):ℚ)≤t
def naf4(A B j g:ℕ):=naa8*(A*j+B*g)
def nbs9(E:Extent19):=naa8*nam3 E.b0 E.u0
def Extent19.openLow(E:Extent19):Prop:=
 0<E.b0∧0<E.u0 ∧
  (3*E.b1<E.u0∨nae3 540 235 E.b0 E.u0 0 0 0≤187475410)
instance:Decidable E.openLow:=by unfold Extent19.openLow;infer_instance
theorem Frugal19.not_open(h:Frugal19 j g t)(he:E.has j g):¬ E.openLow:=by
 rintro ⟨hb,hu,h₁|h₂⟩
 · unfold Extent19.has at he
   have:=h.ux
   omega
 exact h.small ((nai8.checked hb hu h₂).mono he.1 he.2.2.1)
variable{P:Band19}{a A:ℕ}
def Band19.noFee(P:Band19):Band19:={P with fee:=0}
def Band19.tiny(P:Band19)(V E:Extent19)(A B a:ℕ):Prop:=
 let l:=nbs9 E
 let h:=naf4 A B E.b1 E.u1
 let p:=naA0 a
 p.na6i E V l h∧p.left+P.d*(l+1)≤P.rank E.b0 E.u0 ∧
  p.right+P.d*(h+1)≤P.rank E.b0 E.u0
instance:Decidable (P.tiny V E A B a):=by unfold Band19.tiny;dsimp only;infer_instance
def Band19.localLow(P:Band19)(V E:Extent19)(A B:ℕ):Prop:=
 ∀{j g:ℕ} {t:ℚ},Frugal19 j g t→E.has j g→t≤(naf4 A B j g:ℚ) →
  ∀{xx yy:ℕ},V.has xx yy→0<V.b0→ ∀wide:Bool, ∃μ,
   P.noFee.pay j g t μ∧nag3 wide j g xx yy 0 0 t μ
theorem Band19.tiny.sound(ha:P.tiny V E A B a):P.localLow V E A B:=by
 intro j g t h he hhi xx yy hv hb wide
 obtain⟨h₀,h₁,h₂⟩:=ha
 have hl:(nbs9 E:ℚ)≤t:=by
  apply le_trans _ h.low
  have hx:=he.1
  have hy:=he.2.2.1
  exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by unfold nam3;omega))
 have hu:t≤(naf4 A B E.b1 E.u1:ℚ):=
  hhi.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add
   (Nat.mul_le_mul_left _ he.2.1) (Nat.mul_le_mul_left _ he.2.2.2))))
 have hn:=Nat.floor_le ((Nat.cast_nonneg _).trans hl)
 have hw:=Nat.le_floor hl
 have hx:=Nat.cast_le (α:=ℚ) |>.mp (hn.trans hu)
 obtain⟨x,y,hh,hy,hs,hz⟩:=na0H hw hx
 have hg:P.rank E.b0 E.u0≤P.rank j g:=
  Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ he.1) (Nat.mul_le_mul_left _ he.2.2.1))
 refine⟨_,?_,h₀.sound he hv hb wide hh hy hs hw hx hz hn⟩
 have h₃:=h₁.trans hg
 have h₄:=h₂.trans hg
 refine Band19.pay.mix (lo:=nbs9 E) (hi:=naf4 A B E.b1 E.u1)
  (p:=naA0 a) ?_ ?_ hh hy hs (by rw[←hz];exact(Nat.lt_floor_add_one _).le)
 · simpa[noFee,rank] using h₃
 simpa[noFee,rank] using h₄
def Grade19.lowAudit(P:Band19)(V E:Extent19)(A B:ℕ):Grade19→Bool
 | .skip=>decide E.openLow
 | .pay a=>decide (P.tiny V E A B a)
 | .fork top l r=>l.lowAudit P V (E.chop top false) A B && r.lowAudit P V (E.chop top true) A B
theorem Grade19.lowAudit.sound{s:Grade19}(h:Grade19.lowAudit P V E A B s=true):
  P.localLow V E A B:=by
 induction s generalizing E with
 | skip=>
  intro j g t h₁ h₂
  exact(h₁.not_open h₂ (of_decide_eq_true h)).elim
 | pay a=>exact Band19.tiny.sound (a:=a) (of_decide_eq_true h)
 | fork r a b ha hb=>
  intro j g t h₁ h₂
  simp only[Grade19.lowAudit,Bool.and_eq_true] at h
  rcases h₂.chop r with hl|hr
  · exact ha h.1 h₁ hl
  exact hb h.2 h₁ hr
def naD1:Extent19:=⟨1,3,130,37⟩
theorem Frugal19.extent(h:Frugal19 j g t):naD1.has j g:=by
 have hh:=nai8.small h.small h.us h.ux
 have hh':=h.ux
 have hh'':=h.us
 unfold naD1 Extent19.has
 dsimp
 omega
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{I S:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:Extent19}{j g B U D n:ℕ}{t:ℚ}
open scoped Classical
variable{Q:Ratio19}{i:α}{J:Finset α}
structure LowMix19(I S:Finset α) (b u:α→ℕ) (m:α→ℚ):Prop where
 card:3≤I.card
 hB:((∑i∈I,b i)+(∑i∈S,b i))≤335
 hU:((∑i∈I,u i)+(∑i∈S,u i))≤145
 hD:((∑i∈I,(u i-b i))+(∑i∈S,(u i-b i)))≤81
 items:∀i∈I,Item19 (b i) (u i) (m i)
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(naf4 268 1860 (b i) (u i):ℚ)
 mass:((naa8*nae2 (((∑i∈I,b i)+(∑i∈S,b i))) (((∑i∈I,u i)+(∑i∈S,u i))) (((∑i∈I,(u i-b i))+(∑i∈S,(u i-b i)))):ℕ):ℚ)
  ≤ ((∑i∈I,m i)+(∑i∈S,m i))
theorem LowMix19.each(h:LowMix19 I S b u m)(hi:i∈I)
  (hq:Q.used):Q.hold (b i) (u i):=by
 have hb:=(single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) hi).trans ((Nat.le_add_right _ _).trans h.hB)
 have hu:=(single_le_sum (f:=u) (fun _ _=>Nat.zero_le _) hi).trans ((Nat.le_add_right _ _).trans h.hU)
 have hd:=(single_le_sum (f:=fun j=>u j-b j) (fun _ _=>Nat.zero_le _) hi).trans ((Nat.le_add_right _ _).trans h.hD)
 have f:=h.items i hi
 have g:=nc4S hb hu f.large f.us f.ux (by omega) f.line
 rcases hq with rfl|rfl|rfl
 · exact g.1
 · exact g.2.1
 exact g.2.2
theorem LowMix19.shape(h:LowMix19 I S b u m)(hJ:J⊆I):
  Shape19 J.card (∑j∈J,b j) (∑j∈J,u j) (∑j∈J,(u j-b j)):=by
 have p:∀j∈J,Item19 (b j) (u j) (m j):=fun j hj=>h.items j (hJ hj)
 constructor
 · simpa[Nat.mul_comm] using (sum_le_sum (s:=J) fun j hj=>(p j hj).large)
 · simpa[Nat.mul_comm] using (sum_le_sum (s:=J) fun j hj=>(p j hj).us)
 · have hh:=sum_le_sum (s:=J) fun j hj=>(p j hj).line
   rw[sum_const,sum_add_distrib,←mul_sum,←mul_sum,smul_eq_mul,Nat.mul_comm] at hh
   exact hh
 · rw[mul_sum]
   exact sum_le_sum fun j hj=>(p j hj).ux
 rw[←sum_add_distrib]
 exact sum_le_sum fun j hj=>by omega
theorem LowMix19.localB(h:LowMix19 I S b u m)(hJ:J⊆I)(hi:i∈J):
  b i+13*(J.card-1)≤ ∑j∈J,b j:=by
 have hh:=(h.shape ((erase_subset i J).trans hJ)).lowB
 rw[card_erase_of_mem hi] at hh
 rw[←sum_erase_add _ _ hi,add_comm]
 omega
theorem LowMix19.rateItems(h:LowMix19 I S b u m)(hJ:J⊆I)(hq:Q.used)
  (hx:∀i∈J,b i≤Q.width):
  (∑j∈J,m j)+((naa8*(J.card*Q.sub):ℕ):ℚ) ≤
   ((naa8*((114+Q.bx)*(∑j∈J,b j)+(979+Q.uy)*(∑j∈J,u j)):ℕ):ℚ):=by
 have indiv (j) (hj:j∈J):
   m j+((naa8*Q.sub:ℕ):ℚ) ≤
    ((naa8*((114+Q.bx)*b j+(979+Q.uy)*u j):ℕ):ℚ):=by
  have hj':=hJ hj
  have hb:=h.localB hJ hj
  have hg:=h.each hj' hq (hx j hj)
  refine le_trans (add_le_add (h.items j hj').cap le_rfl) ?_
  rw[←Nat.cast_add,←Nat.mul_add]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hg)
 have hh:=sum_le_sum indiv
 rw[sum_add_distrib,sum_const,nsmul_eq_mul,←Nat.cast_sum,←mul_sum,
  sum_add_distrib,←mul_sum,←mul_sum] at hh
 rw[←Nat.cast_mul,show J.card*(naa8*Q.sub)=naa8*(J.card*Q.sub) by ring] at hh
 exact hh
theorem LowMix19.rateSmall(h:LowMix19 I S b u m)(hq:Q.used):
  (∑j∈S,m j) ≤
   ((naa8*((114+Q.bx)*(∑j∈S,b j)+(979+Q.uy)*(∑j∈S,u j)):ℕ):ℚ):=by
 have indiv (j) (hj:j∈S):m j ≤
   ((naa8*((114+Q.bx)*b j+(979+Q.uy)*u j):ℕ):ℚ):=by
  refine(h.extra j hj).2.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ ?_))
  rcases hq with rfl|rfl|rfl<;>dsimp[Ratio19.outer,Ratio19.middle,Ratio19.inner]<;>omega
 have hh:=sum_le_sum indiv
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hh
 exact hh
theorem LowMix19.ratedBy(h:LowMix19 I S b u m)(hJ:J⊆I)(hq:Q.used)
  (hx:∀i∈J,b i≤Q.width):
  ((∑j∈J,m j)+(∑j∈S,m j))+((naa8*(J.card*Q.sub):ℕ):ℚ) ≤
   ((naa8*((114+Q.bx)*((∑j∈J,b j)+(∑j∈S,b j))+
    (979+Q.uy)*((∑j∈J,u j)+(∑j∈S,u j))):ℕ):ℚ):=by
 have hh:=add_le_add (h.rateItems hJ hq hx) (h.rateSmall hq)
 rw[add_right_comm,←Nat.cast_add] at hh
 exact hh.trans_eq (by congr 1;ring)
theorem LowMix19.rated(h:LowMix19 I S b u m)(hJ:J⊆I)(hq:Q.used)
  (hx:13*(J.card-1)+Q.width≥ ∑j∈J,b j):
  ((∑j∈J,m j)+(∑j∈S,m j))+((naa8*(J.card*Q.sub):ℕ):ℚ) ≤
   ((naa8*((114+Q.bx)*((∑j∈J,b j)+(∑j∈S,b j))+
    (979+Q.uy)*((∑j∈J,u j)+(∑j∈S,u j))):ℕ):ℚ):=by
 apply h.ratedBy hJ hq
 intro j hj
 have:=h.localB hJ hj
 omega
theorem LowMix19.debit(h:LowMix19 I S b u m):
  ((naa8*(84164+114*(((∑i∈I,b i)+(∑i∈S,b i)))+979*(((∑i∈I,u i)+(∑i∈S,u i)))):ℕ):ℚ)≤((∑i∈I,m i)+(∑i∈S,m i)):=
 le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (nae2.base h.hB h.hU _))) h.mass
theorem LowMix19.clamp(h:LowMix19 I S b u m)(hq:Q.used)
  (hx:(((∑j∈I,b j)+(∑j∈S,b j)))≤26+Q.width):
  84164+3*Q.sub≤Q.bx*(((∑j∈I,b j)+(∑j∈S,b j)))+Q.uy*(((∑j∈I,u j)+(∑j∈S,u j))):=by
 have hn:=h.card
 have hh:=h.rated (Subset.refl I) hq (by omega)
 have hq':=(add_le_add h.debit le_rfl).trans hh
 rw[←Nat.cast_add,Nat.cast_le,←Nat.mul_add] at hq'
 have h₃:=Nat.le_of_mul_le_mul_left hq' (show 0<naa8 by decide)
 have h₄:=Nat.mul_le_mul_right Q.sub hn
 rw[Nat.add_mul,Nat.add_mul] at h₃
 omega
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{I S:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:Extent19}{j g B U D n:ℕ}{t:ℚ}
open scoped Classical
variable{Q:Ratio19}{i:α}
theorem LowMix19.deposit(h:LowMix19 I S b u m)(hi:i∈I)(hQ:Q.used)
  (hv:V.has (((∑j∈I,b j)+(∑j∈S,b j))) (((∑j∈I,u j)+(∑j∈S,u j)))):
  ((naa8*Q.deposit (b i) (u i) V:ℕ):ℚ)≤ m i:=by
 have hn:=h.card
 obtain⟨_,hx,_,hy⟩:=hv
 have hm:0≤ m i:=(Nat.cast_nonneg _).trans (h.items i hi).low
 unfold Ratio19.deposit
 split
 case isFalse=>simpa using hm
 rename_i hq
 have he:=card_erase_of_mem hi
 have hb:((∑j∈I.erase i,b j)+(∑j∈S,b j))+b i=((∑j∈I,b j)+(∑j∈S,b j)):=by
  rw[add_right_comm,sum_erase_add I b hi]
 have hu:((∑j∈I.erase i,u j)+(∑j∈S,u j))+u i=((∑j∈I,u j)+(∑j∈S,u j)):=by
  rw[add_right_comm,sum_erase_add I u hi]
 have ht₀:((∑j∈I.erase i,m j)+(∑j∈S,m j))+m i=((∑j∈I,m j)+(∑j∈S,m j)):=by
  rw[add_right_comm,sum_erase_add I m hi]
 have hs:=h.rated (erase_subset i I) hQ (by omega)
 have h₁:Q.bx*(((∑j∈I.erase i,b j)+(∑j∈S,b j))+b i)≤Q.bx*V.b1:=
  Nat.mul_le_mul_left _ (hb.trans_le hx)
 have h₂:Q.uy*(((∑j∈I.erase i,u j)+(∑j∈S,u j))+u i)≤Q.uy*V.u1:=
  Nat.mul_le_mul_left _ (hu.trans_le hy)
 have h₃:2*Q.sub≤(I.erase i).card*Q.sub:=Nat.mul_le_mul_right _ (by omega)
 have hd:=h.debit
 rw[←hb,←hu,←ht₀] at hd
 by_cases hc:Q.bx*V.b1+Q.uy*V.u1 ≤
   84164+(114+Q.bx)*b i+(979+Q.uy)*u i+2*Q.sub
 · rw[Nat.mul_sub,Nat.cast_sub (Nat.mul_le_mul_left naa8 hc)]
   have hx₁:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left naa8 h₁)
   have hy₁:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left naa8 h₂)
   have ht:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left naa8 h₃)
   push_cast at hx₁ hy₁ ht hs hd ⊢
   linarith only[hx₁,hy₁,ht,hs,hd]
 rw[Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero,Nat.cast_zero]
 exact hm
theorem LowMix19.local19(h:LowMix19 I S b u m)(hi:i∈I)
  (hv:V.has (((∑j∈I,b j)+(∑j∈S,b j))) (((∑j∈I,u j)+(∑j∈S,u j)))):Local19 V (b i) (u i) (m i):=by
 have he:=card_erase_of_mem hi
 have hb:=sum_erase_add I b hi
 have hu:=sum_erase_add I u hi
 have hd:=sum_erase_add I (fun j=>u j-b j) hi
 have hn:=h.card
 have hD:=h.hD
 have hs: ∑j∈S,u j≤3*(∑j∈S,b j):=by
  rw[mul_sum]
  exact sum_le_sum fun j hj=>(h.extra j hj).1.ux
 have hs': ∑j∈S,u j≤(∑j∈S,b j)+(∑j∈S,(u j-b j)):=by
  rw[←sum_add_distrib]
  exact sum_le_sum fun j hj=>by omega
 obtain⟨x,y,z,w,d⟩:=h.shape (erase_subset i I)
 have hp:=h.items i hi
 have h₁:=h.deposit hi (Q:=Ratio19.outer) (.inl rfl) hv
 have h₂:=h.deposit hi (Q:=Ratio19.middle) (.inr (.inl rfl)) hv
 have h₃:=h.deposit hi (Q:=Ratio19.inner) (.inr (.inr rfl)) hv
 refine⟨hp,by unfold Extent19.has at hv;omega,by unfold Extent19.has at hv;omega,
  by unfold Extent19.has at hv;omega,by unfold Extent19.has at hv;omega,
  by unfold Extent19.has at hv;omega,?_⟩
 unfold mLow19
 simp only[mul_max_of_nonneg _ _ (Nat.zero_le naa8),Nat.cast_max]
 exact max_le (max_le hp.low h₁) (max_le h₂ h₃)
theorem LowMix19.minU(h:LowMix19 I S b u m):75≤((∑i∈I,u i)+(∑i∈S,u i)):=by
 by_contra! hh
 let V:Extent19:=⟨0,0,335,74⟩
 have hv:V.has (((∑i∈I,b i)+(∑i∈S,b i))) (((∑i∈I,u i)+(∑i∈S,u i))):=⟨Nat.zero_le _,h.hB,Nat.zero_le _,by dsimp[V];omega⟩
 have hq (i) (hi:i∈I):b i≤Ratio19.middle.width:=by
  have hl:=(h.local19 hi hv).line
  have hu:=(h.items i hi).us
  dsimp[Ratio19.middle,V] at hl ⊢
  omega
 have hr:=h.ratedBy (Subset.refl I) (Q:=Ratio19.middle) (.inr (.inl rfl)) hq
 have hs:=(add_le_add h.debit le_rfl).trans hr
 rw[←Nat.cast_add,Nat.cast_le,←Nat.mul_add] at hs
 have hx:=Nat.le_of_mul_le_mul_left hs (show 0<naa8 by decide)
 have hk:=h.card
 have hb:=h.hB
 dsimp[Ratio19.middle] at hx
 omega
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{I S:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:Extent19}{j g B U D n:ℕ}{t:ℚ}
variable{P:Band19}
def na04(wide:Bool)(I S:Finset α)(b u:α→ℕ)(m:α→ℚ):Prop:=
 let B:=((∑i∈I,b i)+(∑i∈S,b i))
 let U:=((∑i∈I,u i)+(∑i∈S,u i))
 ∃μ ν:α→ℚ,(nae3 144500 63000 B U 0 0 0:ℚ)+(∑i∈I,μ i)+(∑i∈S,ν i)≤nag5 ∧
  (∀i∈I,nag3 wide (b i) (u i) B U 0 0 (m i) (μ i)) ∧
  (∀i∈S,nag3 wide (b i) (u i) B U 0 0 (m i) (ν i))
theorem LowMix19.close(h:LowMix19 I S b u m)(wide:Bool)
  (hv:V.has (((∑i∈I,b i)+(∑i∈S,b i))) (((∑i∈I,u i)+(∑i∈S,u i))))
  (hp:P.within V)(hc:P.covers V V.localRange)
  (hd:P.localLow V naD1 268 1860):na04 wide I S b u m:=by
 classical
 have aux (i) (hi:i∈I):∃μ,P.pay (b i) (u i) (m i) μ ∧
   nag3 wide (b i) (u i) (((∑i∈I,b i)+(∑i∈S,b i))) (((∑i∈I,u i)+(∑i∈S,u i))) 0 0 (m i) μ:=by
  have hl:=h.local19 hi hv
  have he:V.localRange.has (b i) (u i):=by
   have hh:=hl.widths
   have hf:=hl.weights
   exact⟨hl.item.large,by dsimp[Extent19.localRange];omega,hl.item.us,
    by dsimp[Extent19.localRange];omega⟩
  exact hc hl he hv hp.1 wide
 choose! μ g f using aux
 have aux₂ (i) (hi:i∈S):=hd (h.extra i hi).1 (h.extra i hi).1.extent (h.extra i hi).2 hv hp.1 wide
 choose! ν g' f' using aux₂
 refine⟨μ,ν,?_,f,f'⟩
 have he:=sum_le_sum g'
 simp only[Band19.pay,Band19.noFee,Band19.rank,Nat.mul_zero,Nat.cast_zero,add_zero] at he
 rw[sum_add_distrib,←mul_sum,←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at he
 have hg:=sum_le_sum g
 unfold Band19.pay Band19.rank at hg
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,
  ←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hg
 rw[←Nat.cast_mul] at hg
 have hr:=Nat.cast_le (α:=ℚ) |>.mpr (hp.transfer hv)
 rw[Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul P.d] at hr
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr
  (Nat.mul_le_mul_right (naa8*P.fee) h.card)
 have hm:=mul_le_mul_of_nonneg_left h.debit (Nat.cast_nonneg (α:=ℚ) P.d)
 unfold Band19.rank at hr
 rw[Nat.mul_add P.s,Nat.mul_add P.t] at hr
 push_cast at hr hg ht he hm
 linarith only[hr,hg,ht,he,hm]
def naG7(V:Extent19):Prop:=
 ∀{α:Type*} {I S:Finset α} {b u:α→ℕ} {m:α→ℚ},LowMix19 I S b u m →
  V.has (((∑i∈I,b i)+(∑i∈S,b i))) (((∑i∈I,u i)+(∑i∈S,u i)))→ ∀wide,na04 wide I S b u m
theorem naG7.byAudit(P:Band19)(h:P.within V)(s:Grade19)
  (hs:s.audit P V V.localRange=true)
  (l:Grade19)(hl:l.lowAudit P V naD1 268 1860=true):naG7 V:=
 fun hm hv wide=>hm.close wide hv h (Grade19.audit.sound hs) (Grade19.lowAudit.sound hl)
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
/-- The allowed price for residual factors and their projection costs. -/
structure OnePlan19 where
 a:ℕ
 c:ℕ
 s:ℕ
 t:ℕ
namespace OnePlan19
variable(G:OnePlan19)(r j g B U:ℕ)(V:Extent19)
def price(b u:ℕ):=naa8*(G.a*b+G.c*u)
def cost(b u:ℕ):=naa8*(G.s*b+G.t*u)
def offset (r : ℕ) := if r=0 then 84164 else if r=1 then 55239 else 264939
def slopeB(r:ℕ):=if r=0 then 114 else if r=1 then 20 else 3051
def slopeU(r:ℕ):=if r=0 then 979 else if r=1 then 1400 else 0
def shift(r:ℕ):=if r≤1 then 0 else 3051*335
def credited:=G.price j g+naa8*(offset r+slopeB r*B+slopeU r*U)
def withheld:=G.price B U+naa8*shift r
def scalar:ℚ:=G.credited r j g B U-(G.withheld r B U:ℚ)
def toll:=nae3 144500 63000 V.b0 V.u0 0 0 0+G.cost B U
def amount:ℚ:=((nag5+G.cost j g:ℕ):ℚ)-(G.toll B U V:ℚ)
def enough(r:ℕ)(V:Extent19):Prop:=r≤1∨36≤V.b0
instance:Decidable (enough r V):=by unfold enough;infer_instance
theorem promised{B U V}(hv:V.has B U)(hB:B≤335)(hU:U≤145)(D:ℕ)
  (h:enough r V):offset r+slopeB r*B+slopeU r*U≤nae2 B U D+shift r:=by
 have hb:=hv.1
 have h₁:=nae2.base hB hU D
 unfold offset slopeB slopeU shift
 unfold enough at h
 unfold nae2
 dsimp only
 split_ifs<;>omega
variable{G j g B U V r}{m:ℚ}
structure Crown(G:OnePlan19) (j g B U:ℕ) (m:ℚ):Prop where
 pocket:Item19 j g m
 width:j+1≤B
 weight:g+3≤U
 law:U-g≤3*(B-j)
 slack:g-j+(U-g-(B-j))≤81
 maxB:B≤335
 maxU:U≤145
 mass:((naa8*nae2 B U (g-j):ℕ):ℚ)≤ m+G.price (B-j) (U-g)
theorem Crown.bound(h:G.Crown j g B U m)(hv:V.has B U)(he:enough r V):
  G.scalar r j g B U≤ m:=by
 have hB:=h.width
 have hU:=h.weight
 have h₀:=(Nat.cast_le (α:=ℚ)).mpr (Nat.mul_le_mul_left naa8
  (promised r hv h.maxB h.maxU (g-j) he))
 have heq:G.price (B-j) (U-g)+G.price j g=G.price B U:=by
  unfold price
  rw[←Nat.mul_add,add_add_add_comm,←Nat.mul_add,←Nat.mul_add,
   Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
 have hm:=h.mass
 unfold scalar credited withheld
 rw[Nat.mul_add naa8 (nae2 _ _ _),Nat.cast_add] at h₀
 have h₁:=congrArg Nat.cast (α:=ℕ) (β:=ℚ) heq
 rw[Nat.cast_add] at h₁
 rw[Nat.cast_add,Nat.cast_add]
 linarith only[hm,h₀,h₁]
end OnePlan19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.OnePlan19
open Tests Finset
/-- A rectangular family of propositions holds in the interior when it is
closed under rational line segments and verified at the four vertices. -/
def vertices(V:Extent19)(F:ℕ→ℕ→ Prop):Prop:=
 F V.b0 V.u0∧F V.b0 V.u1∧F V.b1 V.u0∧F V.b1 V.u1
instance (V:Extent19) (F:ℕ→ℕ→ Prop) [∀x y,Decidable (F x y)]:
  Decidable (vertices V F):=by unfold vertices;infer_instance
theorem vertices.all{V:Extent19}{F:ℕ→ℕ→ Prop}
  (h:vertices V F)
  (m:∀{a b c d j g:ℕ}{x y:ℚ},
   F a b→F c d→0≤x→0≤y→x+y=1 →
   (j:ℚ)=x*a+y*c→(g:ℚ)=x*b+y*d→F j g){j g:ℕ}(he:V.has j g):F j g:=by
 obtain⟨x,y,hx,hy,hs,hj⟩:=na0H he.1 he.2.1
 obtain⟨z,w,hz,hw,ht,hg⟩:=na0H he.2.2.1 he.2.2.2
 have aux (a:ℚ):a=z*a+w*a:=by rw[←add_mul,ht,one_mul]
 exact m (m h.1 h.2.1 hz hw ht (aux _) hg) (m h.2.2.1 h.2.2.2 hz hw ht (aux _) hg)
  hx hy hs hj (by rw[←add_mul,hs,one_mul])
structure Datum(G:OnePlan19) (r:ℕ) (V:Extent19) (p:nab6)
  (j g B U:ℕ):Prop where
 pos:0<G.scalar r j g B U
 cap:G.scalar r j g B U≤p.left
 chord:Chord19 (naE2 p.v j g p.s) (nad6 p.v j g p.s B U) 0
  (nad6 p.v j g p.s 144503 63003+p.eps) ((720/p.f)*G.scalar r j g B U)
  (144500/V.b0+1) V.b1 (nad6 p.v j g p.s B U) (G.amount j g B U V) p.slope
variable{G:OnePlan19}{r:ℕ}{V:Extent19}{p:nab6}
 {a b c d j g B U:ℕ}{x y:ℚ}
theorem Datum.mix{A C D F:ℕ}(h:Datum G r V p a b A C)(h':Datum G r V p c d D F)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d)
  (hB:(B:ℚ)=x*A+y*D)(hU:(U:ℚ)=x*C+y*F)
  (hM:nad6 p.v j g p.s B U=x*nad6 p.v a b p.s A C+y*nad6 p.v c d p.s D F):
  Datum G r V p j g B U:=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 have he:G.scalar r j g B U=x*G.scalar r a b A C+y*G.scalar r c d D F:=by
  unfold scalar credited withheld price
  push_cast
  rw[ha,hb,hB,hU]
  linear_combination aux ((naa8:ℚ)*(offset r-shift r))
 constructor
 · rw[he]
   rcases hx.eq_or_lt with hx|hx
   · subst x
     rw[zero_add] at hs
     simpa[hs] using h'.pos
   exact add_pos_of_pos_of_nonneg (mul_pos hx h.pos) (mul_nonneg hy h'.pos.le)
 · rw[he]
   exact(add_le_add (mul_le_mul_of_nonneg_left h.cap hx)
    (mul_le_mul_of_nonneg_left h'.cap hy)).trans_eq (aux _).symm
 refine h.chord.mix h'.chord hx hy hs ?_ hM (aux _) ?_ ?_ hM ?_
 · unfold naE2
   dsimp only
   rw[ha,hb]
   ring
 · unfold nad6
   dsimp only
   rw[ha,hb]
   linear_combination aux p.eps
 · rw[he]
   ring
 apply le_of_eq
 unfold amount toll cost
 push_cast
 rw[ha,hb,hB,hU]
 linear_combination -aux ((nag5:ℚ)-nae3 144500 63000 V.b0 V.u0 0 0 0)
theorem Datum.axis(h:Datum G r V p a b B U)(h':Datum G r V p c d B U)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d):
  Datum G r V p j g B U:=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs ha hb (aux _) (aux _) ?_
 unfold nad6
 dsimp only
 rw[ha,hb]
 ring
theorem Datum.other(h:Datum G r V p j g a b)(h':Datum G r V p j g c d)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(B:ℚ)=x*a+y*c)(hb:(U:ℚ)=x*b+y*d):
  Datum G r V p j g B U:=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs (aux _) (aux _) ha hb ?_
 unfold nad6
 dsimp only
 rw[ha,hb]
 ring
end Aster71.Layers.OnePlan19
end
end
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.OnePlan19
open Tests Finset
def stamp(G:OnePlan19)(V:Extent19)(p:nab6)(j g B U:ℕ):Prop:=
 let l:=G.credited p.right j g B U
 let r:=G.withheld p.right B U
 let s:=nag5+G.cost j g
 let t:=G.toll B U V
 let k:=netM18 p.v j g p.s B U
 let z:=netM18 p.v j g p.s 144503 63003+p.eps
 let h:=netH18 p.v j g p.s
 r<l∧l-r≤p.left∧t≤ s ∧
  naY8 h k 0 z (720*(l-r)) p.f (144500/V.b0+1) (s-t) p.slope
variable{G:OnePlan19}{p:nab6}{E V:Extent19}{j g B U:ℕ}{wide:Bool}
instance:Decidable (G.stamp V p j g B U):=by unfold stamp;dsimp only;infer_instance
theorem stamp.sound(h:G.stamp V p j g B U)(hs:33*p.v≤p.s):
  G.Datum p.right V p j g B U:=by
 obtain⟨hl,hr,ht,hc⟩:=h
 have hi:=hc.sound V.b1
 rw[Nat.cast_zero,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_sub hl.le,Nat.cast_ofNat,
   Nat.cast_add,naX1 hs,nag6 hs,nag6 hs] at hi
 have h₂:=(Nat.cast_le (α:=ℚ)).mpr hr
 rw[Nat.cast_sub hl.le] at h₂
 refine⟨sub_pos.mpr (Nat.cast_lt.mpr hl),h₂,?_⟩
 unfold amount scalar
 rw[div_mul_eq_mul_div]
 exact hi
def grant(G:OnePlan19)(E V:Extent19)(p:nab6)(wide:Bool):Prop:=
 let k:=netM18 p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=netM18 p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 (na2z p.s p.v p.f p.rate wide∨na0i E.b1 E.u1 p.s p.v p.f p.rate ∨
  (p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
   (p.f=118023^2∨E.b1≤251∧p.f=7766500000))) ∧
 enough p.right V∧0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.eps ∧
  p.rate*y*a*min (6*(720*(p.left+1))+3*k*p.f) (12*(720*(p.left+1))+k*p.f)
   ≤ p.eps^2*p.f*(q*6*p.f) ∧
  vertices E (fun j g=>vertices V (fun B U=>G.stamp V p j g B U))
instance:Decidable (G.grant E V p wide):=by unfold grant;dsimp only;infer_instance
theorem grant.ticket(h:G.grant E V p wide)(he:E.has j g)
  (hp:nae3 540 235 j g 0 0 0≤187475410):
  naF7 j g p.s p.v p.f p.rate wide:=by
 obtain⟨_,hb,_,hu⟩:=he
 rcases h.1 with hw|hc|⟨hr,hb',hu',hf⟩
 · exact .inr ⟨hp,.inl hw⟩
 · obtain⟨hr,hg,he,hb',hu',hB⟩:=hc
   exact .inr ⟨hp,.inr ⟨hr,hb.trans hg,he,by omega,by omega,hB⟩⟩
 · refine .inl ⟨hr,by omega,h.2.2.2.1,by omega,?_⟩
   exact hf.imp_right fun h=>⟨hb.trans h.1,h.2,.inr hp⟩
theorem grant.datum(h:G.grant E V p wide)(he:E.has j g)(hv:V.has B U):
  G.Datum p.right V p j g B U:=by
 obtain⟨_,_,_,hs,_,_,_,_,h₁,h₂,h₃,h₄⟩:=h
 have aux {a b:ℕ} (hh:vertices V (fun B U=>G.stamp V p a b B U)):
   G.Datum p.right V p a b B U:=by
  obtain⟨p₀,p₁,p₂,p₃⟩:=hh
  have hd:vertices V (fun B U=>G.Datum p.right V p a b B U):=
   ⟨p₀.sound hs,p₁.sound hs,p₂.sound hs,p₃.sound hs⟩
  exact hd.all (fun ha hb=>Datum.other ha hb) hv
 have hd:vertices E (fun j g=>G.Datum p.right V p j g B U):=
  ⟨aux h₁,aux h₂,aux h₃,aux h₄⟩
 exact hd.all (fun ha hb=>Datum.axis ha hb) he
def select(G:OnePlan19)(E V:Extent19)(a:ℕ):Prop:=
 G.grant E V (naA0 a) false ∧
  (if a >>> 295=0 then (naA0 a).rate=118023
   else G.grant E V (naA0 (a >>> 295)) true)
instance (a:ℕ):Decidable (G.select E V a):=by unfold select;infer_instance
theorem select.take{a:ℕ}(h:G.select E V a)(wide:Bool):
  ∃p:nab6,G.grant E V p wide:=by
 obtain⟨h,f⟩:=h
 cases wide
 · exact⟨_,h⟩
 split at f
 · refine⟨naA0 a,?_,h.2⟩
   rcases h.1 with hf|hn
   · have:=hf.1
     omega
   exact .inr hn
 exact⟨_,f⟩
end Aster71.Layers.OnePlan19
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.OnePlan19
open Tests Finset
variable{G:OnePlan19}{p:nab6}{E V:Extent19}{j g B U:ℕ}{wide:Bool}{m:ℚ}
theorem grant.sound(h:G.grant E V p wide)(he:E.has j g)(hv':V.has B U)
  (hmin:0<V.b0)(hp:G.Crown j g B U m):
  nag3 wide j g B U 0 0 m (G.amount j g B U V):=by
 let n:=G.credited p.right j g B U-G.withheld p.right B U
 obtain⟨hn,ht,h₀⟩:=h.datum he hv'
 have heq:G.scalar p.right j g B U=n:=by
  unfold n scalar
  rw[Nat.cast_sub (Nat.cast_le (α:=ℚ) |>.mp (sub_nonneg.mp hn.le))]
 rw[heq] at hn ht h₀
 have hl:=Nat.cast_pos (α:=ℚ) |>.mp hn
 have hu:=Nat.cast_le (α:=ℚ) |>.mp ht
 have hnm:(n:ℚ)≤ m:=by rw[←heq];exact hp.bound hv' h.2.1
 have hupp:=hp.pocket.pocket.upper hp.pocket.us hp.pocket.ux
 refine⟨n,p.s,p.v,p.f,p.rate,p.eps,hnm,h.ticket he hupp,?_⟩
 intro box l hg
 obtain⟨_,_,hv,hs,hf,hr,her,hm,_⟩:=h
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/B≤144500/V.b0:=Nat.div_le_div_left hb hmin
 have hc:=h₀.weaken le_rfl le_rfl (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ha:0≤(a:ℚ)/q:=by positivity
 refine⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · refine⟨Nat.cast_pos.mpr her,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (horizontalI hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact verticalI hq h₂
   rw[hg.mixed_eq,hg.mixed_eq,←nag6 hs,←nag6 hs]
   apply na2G hf hq
   have hg₁:=netM18.grow hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=netM18.grow hs he.2.1 he.2.2.2 hb' hw'
   refine le_trans ?_ hm
   change p.rate*netM18 p.v j g p.s 144503 63003*a*_≤_
   gcongr
 have hzero:nad6 p.v j g p.s 0 0=0:=by simp[nad6]
 rw[hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq,hzero,Nat.zero_add]
 intro J
 exact hc.valid
def window(E V:Extent19):Extent19:=
 ⟨max V.b0 (E.b0+1),max V.u0 (E.u0+3),V.b1,
  min V.u1 (min (E.u1+3*(V.b1-E.b0)) (E.b1+(V.b1-E.b0)+81))⟩
theorem Crown.window(h:G.Crown j g B U m)(hv:V.has B U)
  (he:E.has j g):(OnePlan19.window E V).has B U:=by
 have hb:=h.width
 have hu:=h.weight
 have hx:=h.law
 have hd:=h.slack
 unfold OnePlan19.window Extent19.has at *
 dsimp only
 exact⟨by omega,hv.2.1,by omega,by omega⟩
def cleared(G:OnePlan19)(j g B U:ℕ)(m:ℚ):Prop:=
 ∀wide, ∃μ,(nae3 144500 63000 B U 0 0 0:ℚ)+μ+(G.cost (B-j) (U-g):ℚ)
   ≤ nag5∧nag3 wide j g B U 0 0 m μ
theorem select.sound{a:ℕ}(s:G.select E (window E V) a)
  (he:E.has j g)(hp:G.Crown j g B U m)(hv:V.has B U):
  G.cleared j g B U m:=by
 intro wide
 let W:=window E V
 have hw:=hp.window hv he
 have h₀:0<W.b0:=by unfold W window;dsimp only;omega
 have h₁:0<W.u0:=by unfold W window;dsimp only;omega
 have ho:nae3 144500 63000 B U 0 0 0 ≤
   nae3 144500 63000 W.b0 W.u0 0 0 0:=by
  rw[nal6 (h₀.trans_le hw.1) (h₁.trans_le hw.2.2.1),nal6 h₀ h₁]
  exact naR7 _ _ _ _ _ _ hw.1 hw.2.2.1
 obtain⟨p,hp'⟩:=s.take wide
 refine⟨G.amount j g B U W,?_,hp'.sound he hw h₀ hp⟩
 have hb:=hp.width
 have hu:=hp.weight
 have ht:G.cost (B-j) (U-g)+G.cost j g=G.cost B U:=by
  unfold cost
  rw[←Nat.mul_add,add_add_add_comm,←Nat.mul_add,←Nat.mul_add,
   Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
 unfold amount toll
 simp only[Nat.cast_add,←ht]
 linarith only[Nat.cast_le (α:=ℚ) |>.mpr ho]
end Aster71.Layers.OnePlan19
end
end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers.OnePlan19
open Tests Finset
def valid(G:OnePlan19)(V E:Extent19):Prop:=
 let x:=V.b1
 let y:=(window E V).u1
 E.b0≤E.b1∧E.u0≤E.u1∧E.b0+1≤x∧E.u0+3≤V.u1 ∧
 E.u0≤3*E.b1∧E.u0≤E.b1+81∧4939≤35*E.b1+118*E.u1 ∧
 E.u0-E.b1+(V.u0-E.u1-(V.b1-E.b0))≤81∧V.u0≤3*(V.b1-E.b0)+E.u1 ∧
 nam3 E.b0 E.u0≤naj2 E.b1 E.u1 ∧
 max (nae2 V.b0 V.u0 (E.u0-E.b1))
  (max (84164+114*x+979*y) (55239+20*x+1400*y)) ≤
  naj2 E.b1 E.u1+G.a*(x-E.b0)+G.c*(y-E.u0)
variable{G:OnePlan19}{p:nab6}{E V:Extent19}{j g B U:ℕ}{wide:Bool}{m:ℚ}
instance:Decidable (G.valid V E):=by unfold valid;dsimp only;infer_instance
private theorem buffer{a c s t h b u x y X₀ Y₀ z:ℕ}
  (ha:s≤a)(hc:t≤c)(hb:b≤x)(hu:u≤y)(hx:x≤X₀)(hy:y≤Y₀)
  (h₀:h+s*x+t*y≤z+a*(x-b)+c*(y-u)):
  h+s*X₀+t*Y₀≤z+a*(X₀-b)+c*(Y₀-u):=by
 have h₁:=Nat.mul_le_mul_right (X₀-x) ha
 have h₂:=Nat.mul_le_mul_right (Y₀-y) hc
 have h₄:a*(x-b)+a*(X₀-x)=a*(X₀-b):=by rw[←Nat.mul_add,show x-b+(X₀-x)=X₀-b by omega]
 have h₅:c*(y-u)+c*(Y₀-y)=c*(Y₀-u):=by rw[←Nat.mul_add,show y-u+(Y₀-y)=Y₀-u by omega]
 have h₆:s*x+s*(X₀-x)=s*X₀:=by rw[←Nat.mul_add,Nat.add_sub_of_le hx]
 have h₇:t*y+t*(Y₀-y)=t*Y₀:=by rw[←Nat.mul_add,Nat.add_sub_of_le hy]
 omega
theorem Crown.valid(h:G.Crown j g B U m)(ha:114≤G.a)(hc:1400≤G.c)
  (hv:V.has B U)(he:E.has j g):G.valid V E:=by
 have hl:=h.window hv he
 have hh:=h.pocket.cap.trans (Nat.cast_le.mpr
  (Nat.mul_le_mul_left naa8 (naj2.mono he.2.1 he.2.2.2)))
 have hz:=Nat.le_of_mul_le_mul_left (Nat.cast_le.mp (h.pocket.low.trans hh))
  (show 0<naa8 by decide)
 have ht:=h.mass.trans (add_le_add hh (show(G.price (B-j) (U-g):ℚ)≤G.price (B-E.b0) (U-E.u0) from
  Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add
   (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left he.1 B))
   (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left he.2.2.1 U))))))
 unfold price at ht
 rw[←Nat.cast_add,Nat.cast_le,←Nat.mul_add] at ht
 have hp:=Nat.le_of_mul_le_mul_left ht (show 0<naa8 by decide)
 rw[←Nat.add_assoc] at hp
 have hb:=h.width
 have hu:=h.weight
 have hq:=h.law
 have hd:=h.slack
 have hline:=h.pocket.line
 have hg:=h.pocket.ux
 obtain⟨h₁,h₂,h₃,h₄⟩:=hv
 obtain⟨h₅,h₆,h₇,h₈⟩:=he
 have hw:=hl.2.2.2
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
  by unfold nam3 at *;omega,max_le ?_ (max_le ?_ ?_)⟩
 · refine(nae2.mono h₁ h₃ (show E.u0-E.b1≤g-j by omega)).trans (hp.trans ?_)
   gcongr
 · exact buffer ha (show 979≤G.c by omega) (by omega) (by omega) h₂ hw
    ((nae2.base h.maxB h.maxU _).trans hp)
 exact buffer (show 20≤G.a by omega) hc (by omega) (by omega) h₂ hw
  ((show 55239+20*B+1400*U≤nae2 B U (g-j) by
   have hB:=h.maxB
   have hU:=h.maxU
   unfold nae2
   dsimp only
   split_ifs<;>omega).trans hp)
def audit(G:OnePlan19)(V E:Extent19)(pay:Bool):Grade19→Bool
 | .skip=> !decide (G.valid V E)
 | .pay a=>pay && decide (G.select E (window E V) a)
 | .fork u l r=>G.audit V (E.chop u false) pay l && G.audit V (E.chop u true) pay r
theorem audit.sound{s:Grade19}{pay:Bool}(ha:114≤G.a)(hc:1400≤G.c)
  (h:G.audit V E pay s=true)(hp:G.Crown j g B U m)
  (hv:V.has B U)(he:E.has j g):pay=true∧G.cleared j g B U m:=by
 induction s generalizing E with
 | skip=>simp[audit,hp.valid ha hc hv he] at h
 | pay a=>
  simp only[audit,Bool.and_eq_true,decide_eq_true_eq] at h
  exact⟨h.1,h.2.sound he hp hv⟩
 | fork u _ _ hl hr=>
  simp only[audit,Bool.and_eq_true] at h
  rcases he.chop u with hx|hx
  · exact hl h.1 hx
  exact hr h.2 hx
def tiny(G:OnePlan19)(V E:Extent19)(a:ℕ):Prop:=
 let p:=naA0 a
 let t:=nbs9 E
 p.na6i E V t t∧p.left≤G.cost E.b0 E.u0
instance (a:ℕ):Decidable (G.tiny V E a):=by unfold tiny;dsimp only;infer_instance
def auditS(G:OnePlan19)(V E:Extent19):Grade19→Bool
 | .skip=>decide E.openLow
 | .pay a=>decide (G.tiny V E a)
 | .fork u l r=>G.auditS V (E.chop u false) l && G.auditS V (E.chop u true) r
theorem auditS.sound{s:Grade19}(h:G.auditS V E s=true)
  (hp:Frugal19 j g m)(hv:V.has B U)(he:E.has j g)
  (hpos:0<V.b0)(wide:Bool):
  ∃μ,μ≤(G.cost j g:ℚ)∧nag3 wide j g B U 0 0 m μ:=by
 induction s generalizing E with
 | skip=>exact(hp.not_open he (of_decide_eq_true h)).elim
 | pay a=>
  have ha:G.tiny V E a:=of_decide_eq_true h
  have ht:(nbs9 E:ℚ)≤ m:=by
   refine le_trans ?_ hp.low
   have hb:=he.1
   have hu:=he.2.2.1
   exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by unfold nam3;omega))
  have hg:G.cost E.b0 E.u0≤G.cost j g:=
   Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ he.1) (Nat.mul_le_mul_left _ he.2.2.1))
  refine⟨_,?_,ha.1.sound he hv hpos wide (x:=1) (y:=0) zero_le_one le_rfl
   (by norm_num) le_rfl le_rfl (by simp) ht⟩
  simpa using (Nat.cast_le (α:=ℚ) |>.mpr (ha.2.trans hg))
 | fork u _ _ hl hr=>
  simp only[auditS,Bool.and_eq_true] at h
  rcases he.chop u with hx|hx
  · exact hl h.1 hx
  exact hr h.2 hx
end Aster71.Layers.OnePlan19
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{α:Type*}{S:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:Extent19}{A C j g B U:ℕ}{t:ℚ}
structure OneMix19(A C j g:ℕ) (t:ℚ) (S:Finset α) (b u:α→ℕ) (m:α→ℚ):Prop where
 nonempty:S.Nonempty
 hB:j+(∑i∈S,b i)≤335
 hU:g+(∑i∈S,u i)≤145
 hD:g-j+(∑i∈S,(u i-b i))≤81
 prime:Item19 j g t
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(naf4 A C (b i) (u i):ℚ)
 mass:((naa8*nae2 (j+∑i∈S,b i) (g+∑i∈S,u i)
  (g-j + ∑i∈S,(u i-b i)):ℕ):ℚ)≤t+∑i∈S,m i
def nbN9(wide:Bool)(j g:ℕ)(t:ℚ)(S:Finset α)
  (b u:α→ℕ)(m:α→ℚ):Prop:=
 let B:=j + ∑i∈S,b i
 let U:=g + ∑i∈S,u i
 ∃(μ:ℚ) (ν:α→ℚ),(nae3 144500 63000 B U 0 0 0:ℚ)+μ+(∑i∈S,ν i) ≤
  nag5∧nag3 wide j g B U 0 0 t μ ∧
  ∀i∈S,nag3 wide (b i) (u i) B U 0 0 (m i) (ν i)
namespace OneMix19
variable{G:OnePlan19}
theorem basic(h:OneMix19 A C j g t S b u m):
  1≤ ∑i∈S,b i∧3≤ ∑i∈S,u i ∧
  (∑i∈S,u i)≤3*(∑i∈S,b i) ∧
  (∑i∈S,u i)≤(∑i∈S,b i) + ∑i∈S,(u i-b i):=by
 have hw:(∑i∈S,u i)≤3*(∑i∈S,b i):=by
  rw[mul_sum]
  exact sum_le_sum fun j hj=>(h.extra j hj).1.ux
 obtain⟨i,hi⟩:=h.nonempty
 have hn:=(h.extra i hi).1.us.trans (single_le_sum
  (f:=u) (fun _ _=>Nat.zero_le _) hi)
 refine⟨by omega,hn,hw,?_⟩
 rw[←sum_add_distrib]
 exact sum_le_sum fun j hj=>by omega
theorem extent(h:OneMix19 A C j g t S b u m):
  (⟨14,6,335,145⟩:Extent19).has (j+∑i∈S,b i) (g+∑i∈S,u i):=by
 obtain⟨ha,hc,_⟩:=h.basic
 exact⟨Nat.add_le_add h.prime.large ha,h.hB,Nat.add_le_add h.prime.us hc,h.hU⟩
theorem crown(h:OneMix19 G.a G.c j g t S b u m):
  G.Crown j g (j+∑i∈S,b i) (g+∑i∈S,u i) t:=by
 obtain⟨ha,hc,hx,hz⟩:=h.basic
 have hd:=h.hD
 refine⟨h.prime,by omega,by omega,by omega,by omega,h.hB,h.hU,?_⟩
 have hh:=sum_le_sum (s:=S) fun i hi=>(h.extra i hi).2
 unfold naf4 at hh
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hh
 rw[Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
 refine le_trans ?_ (h.mass.trans (add_le_add le_rfl hh))
 exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (nae2.mono le_rfl le_rfl (Nat.le_add_right _ _)))
def scope(V:Extent19):Extent19:=⟨13,3,V.b1-1,V.u1-3⟩
theorem close(h:OneMix19 G.a G.c j g t S b u m)
  (hv:V.has (j+∑i∈S,b i) (g+∑i∈S,u i))(wide:Bool)
  {s l:Grade19}{pay:Bool}(ha:114≤G.a)(hc:1400≤G.c)(hp:0<V.b0)
  (hf:G.audit V (scope V) pay s=true)
  (hl:pay=true→G.auditS V naD1 l=true):nbN9 wide j g t S b u m:=by
 classical
 obtain⟨hB,hU,_⟩:=h.basic
 have he:(scope V).has j g:=by
  obtain⟨_,hx,_,hy⟩:=hv
  exact⟨h.prime.large,by dsimp[scope];omega,h.prime.us,by dsimp[scope];omega⟩
 obtain⟨hpay,hclear⟩:=OnePlan19.audit.sound ha hc hf h.crown hv he
 obtain⟨μ,hμ,h₁⟩:=hclear wide
 have aux (i) (hi:i∈S):=
  OnePlan19.auditS.sound (hl hpay) (h.extra i hi).1 hv (h.extra i hi).1.extent hp wide
 choose! ν hν h₂ using aux
 refine⟨μ,ν,?_,h₁,h₂⟩
 have hg:=sum_le_sum hν
 unfold OnePlan19.cost at hg
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hg
 rw[Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at hμ
 exact(add_le_add le_rfl hg).trans hμ
end OneMix19
def nad7(A C:ℕ)(V:Extent19):Prop:=
 ∀{α:Type*} {S:Finset α} {b u:α→ℕ} {m:α→ℚ} {j g:ℕ} {t:ℚ},
  OneMix19 A C j g t S b u m→V.has (j+∑i∈S,b i) (g+∑i∈S,u i) →
  ∀wide,nbN9 wide j g t S b u m
theorem nad7.audit(s t:ℕ)(p l:Grade19)(pay:Bool)
  (h:114≤A∧1400≤C∧0<V.b0 ∧
   (OnePlan19.mk A C s t).audit V (OneMix19.scope V) pay p=true ∧
   (pay=true→(OnePlan19.mk A C s t).auditS V naD1 l=true)):
  nad7 A C V:=
 fun hm hv wide=>OneMix19.close hm hv wide h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
universe v
theorem nad7.fuse{V₀ V₁:Extent19}(a:nad7.{v} A C V₀)(b:nad7.{v} A C V₁)
  (h:∀x y,V.has x y→V₀.has x y∨V₁.has x y):nad7.{v} A C V:=by
 intro α S b' u m j g t p hv
 rcases h _ _ hv with h₀|h₁
 · exact a p h₀
 exact b p h₁
end Aster71.Layers
end
end
end
section
set_option linter.all false
set_option Elab.async false
section
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace Aster71.Layers
/-- Prefix maxima of the individual price over the residual affine rate.
An additive offset keeps the entries in the natural numbers. -/
def nw7Y (b : ℕ) : ℕ :=
  (if b < 94 then (if b < 47 then (if b < 30 then (if b < 23 then (if b < 17 then (if b < 13 then 0 else 582925150645530415053437381359524242435561408076782581526389597198839796903503330336296693180244905908959326307496747137263918788129480119076424496413743851775688222157347025409806908452178074411452867830664509508009621045101416089716229296253489043180511697147203946266612876495437083494667370386776645646087173810155034280912849577877416413898300864315801800712539014196517392314919601133837162960878927605782884998010349713660137793378041404672764193422413289799127034778068913633664378012105213745178249226315019744829099564136201860075757765175363295312541278767049232842278868615601965531480430926701173531904247063947444205884897711905794608734151776220087325992935141427652496886704088001500812114483976660849100589467053059446388629176320) else (if b < 20 then 582925150645530415053437381359524242435561408076782581526389597198839796903503330336296693180244905908959326307496747137263918788129480119076424496413743851775688222157347025409806908452178074411452867830664509508009621045101416089716229296253489043180511697147203946266612876495437083494667370386776645646087173810155034280912849577877416413898300864315801800712539014196517392314919601133837162960878927605782884998010349713660137793378041404672764193422413289799127034778068913633664378012105213745178249226315019744829099564136201860075757765175363412055772785541228059830539037130282917535751277534872365949875295888955189520108414536053726383895691815268715692517017519030622330362511148759539776334656008476048766202418441801115905470496768 else 582925150645530415053437381359524242435561408076782581526389597198839796903503330336296693180244905908959326307496747137263918788129480119076424496413743851775688222157347025409806908452178074411452867830664509508009621045101416089716229296253489043180511697147203946266612876495437083494667370386776645646087173810155034280912849577877416413898300864315801800712539014196517392314919601133837162960878927605782884998010349713660137793378041404672764193422413289799127034778068913633664378012105213745178249226315019744829099564136201860075757765175363412055806778372768332924855170775502275527900371494406895992960060313800015347939509079589032784040666489551524609604137295095604511440120922022861985613297070066573171403751906967133936070688768)) else (if b < 25 then (if b < 24 then 584817445150656355829979228637313026965262346729087450582439461164377471361017564403588444966036330087036183745644288789164668566718533091523091440250262300471711978793926332924788174193686843046605352136946853533395425267809887089350719898551198941374837941186880194229837390552324678778186358904535307378336682771353631112215233061204922710027331056827513164522481581690484658351181044306414308555390886949260505229948238039256119409779617495335619034976288282248077518282096570068846655021265959295440382351683882798757970192315724235400453063812808008929577251472812420197532800138852556387369040624378164118770546042210317877630181292627651983666926077001407386486137823982661013629470539060849924693182362097512830710994730647311063474765824 else 626874510885969895054276354551173584865262977469620522955339616930229253379180743529234604598221451270305067269790517988924107287382745109196122648639935336519176396525992445035209947465948203752740046689869470745004773454596424624579716232855791765404805619409742468325781070024768631755819369602697471311859006215334005773242195450767129118213002098489537406425540379461028808113427074440283081991864207300509918831907233513143239453779143858795910406814028471519360240806612529514985674665586954866762300533780845050162121156596613435258646668337328537118932667248337271994045337379697664138648516596773510032963010675467243138077569961935426236312326904332560517738560751661888401406478545574128897733001802245145165132714037453068614334676992) else (if b < 26 then 681586979756721084443075892606083990747136359774990205142399845575428372665228135463300167792028987332388540712646028640990872561963340300977787695288867593036580042168591844977038220523906936198015922412553197999223228494988169943491404051891311480826885808348821036603521066051079334693171858422517274691697409821781296814713421945589016362359875063481330711496817395968076962572662922724841259220721158554624371350622101268573211548225564624877281661776970603279759136099865415965953939353803620055833557895684865991292087293524341093613675342072006918647784655471341039959794062839717071748775565542821853002997192601228484683375580631009526019636703297958805527710228689899035369816611735322636143475091998464250709702461327655548772992155648 else (if b < 27 then 736168191205151399327144204260222920245446671191182670978751413136312739965783210583449540110521511312755700344762981490613655192942382685422111682249717645020155450356630830524763746825229222263974862807633525667865789600856784326012260152848377330478261286718673506756644332778646389402765804686191968587217928413578974203146332823070267331630745914760483420947952492173474192428732791527185688929701976803165313263126215296004612158412289686596367002808094175739492303667106746577968018182884540225114098127626204452170370805676279610574486883907003296743361858370244476008126402756482147938568111699193166278090432844662045318670789416465257376770443130169064811447023150760236806770316400625810144894874456082464803903512729307324651665358848 else 746789104294615494668312607189314884282091823973772427356927239208781421458536512776167985104761238924967426197024617005039250771034697345801959095343702695215756997721477695247577671883061675123703546399541942134048540469353462595637060007363269302424450783611885280006881345201986591832227873187600411026606790848976878961496704859550085907012493058490451498064109031948555439783345125955888859584442297099536700493919087218596619175294173923536447914609742496023451417983705594586473128673575949364330076132202046768643358541699503569659591617444084576150740131029083200197199311950046494114797906455806142898040788985089278708427445853386269278009330860930278569651473107002829912589602094518037537824337653413197922033960671908641248949305344)))) else (if b < 34 then (if b < 32 then (if b < 31 then 790738464535054974669151580380964226711793393366610368785877258940170877934213925969105896522737784286313167159318387856699439270287962335921657247569894179959245172090123114872980710896831804464990725258746903371043692878848471130500546943965572024648744705874423802066049538731318140092686245035660570031818762355709876987367810048797136587134063053005084041653719162431362432054504697382736416773180916565093621197196118510810333725744738915879547890130903823060199358993420366013420228331421485830489904765328773161337459909307665626799516549160260591251603525737841206461592454573407900536044565931864179498820578421501694172762140506589378590056760305594990963573800408865483577326376126737699189501680555313521045888865477106843987478577152 else 869821061483381863769715486845778747808543604095883220087845562239808949193334806353610898900032563520392238129299463829198982040223528756669645709639422411590758238462772787319885631770290748003444260139795153680519788429034860305976657086234026151498332823833147922147627220789960618579055475743905611185252050160251417573208537592353253928008997091557109722753198044643733824333035500332436626655708437541056716382664166262874875710977828403556912842010913533534478075917457031290896192810696572216594758586086407390002195786289147762004265498844709393908646792475361553585184582244058585487557537399385716210902159709581086643896523814698261709360604812348022957458407500164834608540098277172662595180873786427167428154065494124990493215424512) else (if b < 33 then 916756528081621238753189860654979177964305036217502833495417621639359013338962427063142152731425633740784118285895424686459775681412120113713852969769484049478838814922667634411126159497540032474191717701977455489366527848931097643731565609121154320006158911545556299860275362071704167910269573547793639008691542466717126046380657596564874271742924250702633517443791033184546122291271914678587038388865323406423422079827782760936865761091407391988015932824816842599589704694656672403578568830668376084639394970386093962791061158042501685467023989200024298556925754349756209893652306929977139789027396666636536878422652789754348236679703464104199005219950120836155925597092041944392757778791661785223689609886142214869066357695121654628787326812160 else 929827579721074991516007823065138701160794178931400628420155121285703065227572309782296160731545586878367035271943472513173047273400087177724066830374336917639234128105975567823858024012586151081169860742482664219632632161859553392651890867763264596772578861089734689219665710372495319041393265386368883303548434770680199188496218020252160988362992350649983173791344801256353292687442165499800343156246063900175209046712212019160232514146653155605186976904328211262611761839280880004565613678544609627956300500916248491402027905616572585535746702663965593865693801856504000709715359717097892721015006562513910434294341239627425335928634679190115150648605196679832461267718706039158660558826656286370625281534522906745631440582805757982381222920192)) else (if b < 40 then (if b < 37 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995785470050852252525738917337976199143022390478841234034025472501001939982534252727521218366292461503658052205504677601362924283798100746366856220418585601417440271838959579971977216 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995786360447090739896907239725223988128817943569820846684331546278336605505518554757383864833430021082037151739233360559871947847659757249341994113732776345007947408713447156341538816) else (if b < 41 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995787250843329227265790980914844187601012444329409918532161075076673765024944790364262089042219893354977072827829933234565525656646080749112966803509956310444127315231537402338082816 else (if b < 44 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228135958176755522643628136715840984460748977476708436812101809556884443778934273193544495936768923073504065301969996292716964567218649648009043631127992245629125973860132323328 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228141241764460847945910051636195734999928279823934362536958545249346649574544524043986234785545472123585407269818093284268630987893244777075949107372783088899408145980460105728))))) else (if b < 71 then (if b < 57 then (if b < 51 then (if b < 49 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228148034948653409048843712089481236412906993363763317360794213510636923267589972301359519483220684222483116447937658710095636505824724913715090801048323720322117901325202096128 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228427302641552515271334459341883896853251754388796278676526830009757341970063917818267449155049147510283993931012689877831015625416333993543814700409845555411686834310226116608) else (if b < 54 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228427302641552822816616017482430559809596262328499614982914454717170605263075484752787834813393392097661697453141748599814137046217580462846275410204257985988928746959570731008 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228427302641553218231978020805990538580014219677947748752997946090210328223277108457265044956768323187802747346294397516988313128473210909155933575163151444578670557475014443008)) else (if b < 64 then (if b < 61 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228427302641567562037491309031773317055066990345640636976998316041927542796470370529030626277692913115137655189579365272516359696657101307846460548990207393840321523900116631552 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228427302641567562039837693321004736020598566024469730965244063975306420482063644100945417335604737382375141318832236438458021960238339360695281075955741165746610874222800535552) else (if b < 65 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228427302641567562042854473121445131833424877611526274801143048900361657722554021447789484779053545356348176957767257532818503396096091512541234755001449972166908809466926333952 else (if b < 67 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228427302662932542175679350203612414550190749716023230385460589789439900023660830279220513607777147343611168188840216080863765814552149864030847374615769809456768338037577875456 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228427302662932542175679350203788014245865382148243402964107911530458036975814881160579167959697061798611993309639303567979422089968835672376282240815476655793972342507706515456)))) else (if b < 81 then (if b < 74 then (if b < 73 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228427302662932542175679350203924591786945651817747981636388781695383828783043753141251268565877996876606873314562825348192639894456066181092073912570362856459764041843690438656 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228431340921412951757190391419735887925564814501516659779103180194792992601022723566984161297868774642686396233552956445679453411964644581088264131533073753791865036517987581952) else (if b < 78 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228431340921412951757190391419735887925575035749058996853060504954981770957360458229127664384705714019134472736676895204947918989375417280564306531457381303221848525268741783552 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403510995826228431340921412951757190391419735887925582985608258592355027313101795240323844983628630475792507059750588605937338059012020664727597836797608847510061069916759525739769628721152)) else (if b < 88 then (if b < 84 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511025393123638865017620368725945038121833306973970472185841746387048023905073297703426724205042387536425748937171466622732363085983511416415552975784430585715338028582701924350439718912 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511025393123638865017620368725945038121833306973970472185842341341959080873570720038641447707810729528699075724749843000740091456298736237172012266632493542008912029570469125777640128512) else (if b < 89 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511025393123638865017620368725945038121833306973970472185842804084667680737957604077141788209950887837296147430675640944330856712640818369720301473815515361615123078800550464909226278912 else (if b < 91 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537858123117930394572675708774375664529903015697072536502184891953812188548900547949468514503131472195099345974984704 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537858387330986742276097862928422617375889390302650658692234350601147124590844290131116389295045677219425524650082304)))))) else (if b < 185 then (if b < 118 then (if b < 105 then (if b < 98 then (if b < 97 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537858651544043089979520017082469569156597466502596913826295142820932060121209102182550296799688623482267438367637504 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910077676400785185034417171301766458720004740299905893159126540420295948024310093188843458998369779712) else (if b < 101 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910077767660693182662393317147380492768238994620683749329192279806576265281618318833252585601669005312 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910077884994860608184076933234511013563895740257886257097191390953668702642615836820412020824328896512)) else (if b < 111 then (if b < 108 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910081028637282107282136762098509932523653335471841655350536946561986854198415093307000204867590422528 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910081028637282107282136762496053555115929948490896178408159802707741198853729057891772409915667120128) else (if b < 113 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910081028637282107282136762893597177708206561476277981198630117656683522694052322685526441979520483328 else (if b < 115 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910081028637282107282136770067488536210818567079764397406036906959941828989580427784436558613559902208 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910081028637282107282136770067488536210818567079764405400801793261611169082147454189172638910259396608)))) else (if b < 129 then (if b < 125 then (if b < 121 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910081028637282107282136770067488536210818567079764415677063599015363442338448949839391330892416811008 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910081028637282107282136770067488536210818567079764498766275587652258475377915263097319648530102484992) else (if b < 128 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910081028637282107282136770067488536210818567079764498766275587652258476556008638608497320764572172288 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910081028637282107282136770067488536210818567079764498766275587652258476556017020809004414384826482688)) else (if b < 161 then (if b < 131 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910081028637282107282136770067488536210818567079764498766275587652258476556017471204707718077238738944 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511179445064456606684532068379264984161281863954259863779672986410094537866888532552910081028637282107282136770067488536210818567079764498766275587652258476556017557751091074197371224064) else (if b < 169 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094403511202786267610809967397477417646794167258918042182498869644290498085353914088552092753622472336871898436091188697621520430147122958577029159443844448526435631621201543795743425784971264 else (if b < 177 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094404921957812896041181473390924357362540868106610423005215839803355756936716369095633479978631075915319190581522334653857115330339499624966484439202997877247453908952290456952196486339231744 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094412315455080813061853166050164743815207477154023229102621576829744387781921994284860432627806940651969738955457146343411953413772880973626779102168713704980871370728016420163141491851526144))))) else (if b < 257 then (if b < 217 then (if b < 201 then (if b < 193 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094420388814166469578678577574622637068119291631083189783696806916030823767652251962392638247065620263476558400197676460155754768806562942030521775305428139402584684362714501670941799179354112 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947419886965451995656507555584364964422770990857467317437356930724793108880611803965531217686831447805612784179163892570246534475463258143282522383516543356424424953320226018094429396983251517902715352538754602171368263573907988017317589959676741844299434880467786726460897425593472119021999234072477903028875263427041202809658970195322157117210654941535868920266752) else (if b < 209 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791656604623285035734875342285947432414193079295815501866762042267568263856053865325017460616937715663273716611216683967232841526212426834756894939904671516527250686742969852028280273449962644076990235448677272789473980210951259905968669844707988263393199722994954299705699340249098865477399671205619624757424717688543184221959559375774483969005134036125693800582489727986105808800830299830222848 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850169644190435403499586398709417990636714300576929107442370002399065791703072976059282525739138754734197406974663756736727907229503335735386976086895475252863135185396023968040293161230715629651033748679352743986630536870671263277040945168942600112853007721458535797721710186914118015271487321484099481287602554944859341123124636932132031454443342763598872304233145274577125015745923393074882270537074971559946299319636924440691898656389918781987805377413559353344)) else (if b < 233 then (if b < 225 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793850170125190773362247139715491387785708135832433605766316763827119987651793514006861251468785259797855034315427902725413471228265945333286630686819244141451912307024711694049464044366923525845127438474869995510344452389146009476253916210914622692506165179049916943909114189660557835488604710928683011695582600183532638941554744704599343334471558705709536842320302113921136674566466561720719827070265579415166935560918827915236538189111150123190832651180078054506496 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073046793897510741506416178922028047164257934273108992244866018274221698088417663850615167895742095497753166776626903642683648974728518064750831032576051020218602493457297945920575609536932962027739595131016585313169786861656388216654621722505071850069553061789645222190421651841545062407686470469155388743215541155858752487271635280883606964659498422068110055364782029353886099958282153361616136839919708827049558971491208997078337336174392855520950932087073119160309383168) else (if b < 241 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856073053764060906298953808613201128634203634881699645795617528684843657957236059048702872766675767993610586938226571985978389924767428832291477969528984086800062611204263240737773450313925116721516436227789234692084231458490369785917944304049437515083821895163306750196435719462997296371325445645553897233534072798958070499098674335239582550963766501482917645385923603262318916661318413303678484236057501531585800285139104780205532105614693869707945199673515243697589792538624 else (if b < 249 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446152856727842138746382477807537452429535494406741202840718777595185057696696564523094506753361314045703164225579591935146703020290428116322686567820214757325813473969064247839176433275302592338591979767885473083796246201279080074114760796890647149319550522781865224704997451331065768956816587834003054015195995507016873756657003233325964034373906871577482162349668966176493279279125761059137423151790791965805025131429822535759110696289864019473955216447519940961943760225181892608 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870583446216971111562016500825109545146162460386268247338329651459667322154806401345656198163058970573891169755151376262812388357255600277514060447092199390515255984598423288670245801081314675743288155387196592829454812921980942765552567255046534425285657989571924114133293002067749389103726178891175596015573249641207451079360629730334112409010524629937504404338955262598541427087983898656608392514812327187886889181837204793608403956997870035143283008987477039225993924781018165528231936)))) else (if b < 297 then (if b < 273 then (if b < 265 then 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907633320851756633244870593283719295846767029403612097893291959381545403498618475147643141594301711012796940276113845582250202182676162601836147845316612123207800538932891481454056987339629058730213879820540435002876030480219394580887296731196033711383918084085765626339092711986729802539710655108577482856361138089883379814648242220282996706338382110013730344789721858692942110795919254871614216910399455293544749447189182527386402140456056711331713341079848109073884394080791514177471789112345942665640017920 else 930571371780893280376151439336177067334318247303404854407504200763486659812028771727821242358330655341426146866128633393688948920475553085968999501940136076664260807015151249390440255633526013897299160932235261871229364457490628698866603907637179039982506712735138339978527364952308563281526399266479773961862766694886533521210392406887893520276579261353211251897792689968249856163923036564684070377492269693990298806444322227420158114259829825250900933134860470227808242606877080799377543155457469004159268149558782071748271256184633992875603404094377341887158946597366984302778814101093138317128236281144299062747527073805970114261544858964005779505704483991770884345463786754250071360261078947376505576661071995337496023410358700647662145765376) else (if b < 281 then 950905334122102089067430595922358283754630645885108620738120947075246988231213518150337812125881277000645094713043546288969260125082775489312085331952204262363151926017468779276857440682455498826481058766795247670028266480698996261412950929198901731351167777972570038629613465523254890015741426539591084931277812380346910573830682792351213028770172173442933022065648006289273253539818278658925820689471592355632730514364546044640836114824086268651169100207396095304747830120580430582508161889785073311887671394272022661701461241949256313675567476388393161821002499762793120487188708549689123592233105737370672505751416687532569473661166268027367993831293972578204265245524750253027864472043425846459766019118650654904120150299127112333382939312128 else (if b < 289 then 971381492004158511805501914442708599590469704596754371448672076228348297968014941121263588675023161748390049188258563470230552526925013433937290643293028169640356968928893424756885934717741133999922969872925583019867720266307422338382698949437704791581102626771841346069823236127264013546074065298228164484867874665686640447807919097490471909426498880852896450113119025645959507989999906514789502018403447429995696771026309778413972886054898823950127966623463813496273675197726957457363264057918965982364075628455548869925231327700934776852811691881218879583170901079905369986135448435303872097705280671916928724245885858613866878051170418535962300721487596042441084463157346930472586715502262476513466741467996216130914135978275544787318298640384 else 990391942003631835907407871487777429143187805045921206242976489939934877200152159670125233783147411583636166110226351857534038741883245029962187454783600792956480026931060109502767089970586451270992436487484622997443025116407552958988159451133773017371501540881421224451812862895302398533102978846578188130241554287439017862857297675659292387300802202155522752434969790411942793371632208445073197611183129117625416511452669484235400080712565608730892122669626617470623859848537581173861343619004142110406895750207042981778168773734647098493454935226759302832894834760544999884964404481878357759819142692119207223985671169061907510475742564490497574845754435929117862763923131877885126727908066979719269693737118878196338982033169048278928080240640))) else (if b < 313 then (if b < 305 then 1010463389500198895589224575272415692796374061849270539872175914083065701648352272464809421800068009079422486335664149147926384659287361818630591165419504569587714671024256810600978781506243043441540463666837809625090139270569658648752843007297343324808430198758912062674454384828185273361180111390434513440518137777609105639966394160664922753756122452207490108453724769321942407108856186605067778401028190047890396789750926135663661819606017018439006176953118415394955350098474528072566686635563649619237394960727727414185474652512109606933627095156073729966814057113902160457728220934583738966440785608996314117017438048470182220447884213080408659193196787893538035816648954380054199873438404475814877345107756707289273616327946310113754251001856 else 1259108699850042165718411120467182455392684682913977380231282894803310879499297756960047003271805895877359615144738812910977505855162229851333671901209894024836339155779868477829615387494551301327588285923544424567691882568887362485118394287248449716446720253729550610073411919748236232811779226914653579900031650528860569045548945276276906127196089713341725496474617510783583398648134372726591925820514797713712484902162898996844722227522059223062901916447579205812341418711145343407171183489941556388924598445191198710276533672843459150677211413597778945014254206919003820099886973240939420252455805877483457700480381285254917771521494709573972311273442203925998805300150154130895960945545147927795616011572600288249183300773788935450116633919488) else (if b < 321 then 1264709016535732811253610113566765447758042374185538611194852434400740297546969941020471147285246411363922337736250612481920765315495149631060223781234734751613010620507779491977999249111039680178444193234622806885596690441874282437793880925262481322663454571349864130057059036494631890529477042643511584564261411153910751575183744949477387188572179069214536006709823259667463399865278065815375154901932057221230561143301159163346776729055272913401078698896161113462073147865187549396333665645988276773168894386569490232790794438363090910051965846183105086683648346139437223705863258339794109452272135822313462655156227028687839777038026839616954043502084406945518919157411773316830090737397007486679176741697232474407009762110627431765650148687872 else (if b < 329 then 1271512526259364806415512015340086973639394881941224325373251367271054942128321695875127040989074537599551270259532525241933865675508970144712402041733662353283107595235827638072324955996695484173038674382065685404613859381323235974051991645662340031778315402521416882849692838479510990334961498470366426168071784413249059257669771114967034102978287622638145650003373993663114495093917474216201655856310056076066974076871467412495757002402262982522848149448930540333426928204668510578480274827748159739965675784103274074595228415224831055229890176394184891602326382458010616367811010940355860784861505403728038986813211506061428619677251346010381934274088217981853966747513536818311172817816396058327399880971807683859910405356086039147463116324864 else 1275953402381221060492251841899521924616612113691720145238894400623704050970811748079291498937232446364286554189520397557955278450694840126292441227847110273344296295781788325072801221262895253339928319632647371383264937499355832655275131440650029157020491443446899869399225513087004422040792188286609297054160227408894321185466116168325228069616358479052913359291447302348378714809074387095197732041965148576169198596211572153901683032914928526033199269906204474915050135307287916108948961849925832544659394831368091180338958631632976551921589980358330230504228766292963666883487518264838290111278360789667456978216323560424253491239188965167304106599361702450951135327304307150634511193976492401071969555460263690894135506184358092588009440411648)))))))
def naX7 (b u : ℕ) : ℕ := (nw7Y b >>> (17*u)) % 131072
def naC2 (b u : ℕ) := naX7 (min 335 b) (min 145 u)
def nbv4 (b u : ℕ) : Prop :=
  naX7 (b-1) u ≤ naX7 b u ∧
  naX7 b (u-1) ≤ naX7 b u ∧
  (13 ≤ b → 3 ≤ u → u ≤ 3*b → u ≤ b+81 → 4939 ≤ 35*b+118*u →
    naj2 b u + 60000 ≤ naX7 b u + 200*b+1500*u ∧ 0 < naX7 b u)
instance (b u : ℕ) : Decidable (nbv4 b u) := by unfold nbv4;infer_instance
def naj4 (a : ℕ) : Bool :=
  (List.range 14).all fun n => (List.range 146).all fun u => decide (nbv4 (a+n) u)
theorem naj4.take {a b u : ℕ} (h : naj4 a = true)
    (hb : a ≤ b) (hc : b < a+14) (hu : u ≤ 145) : nbv4 b u := by
  have hd := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h (b-a) (List.mem_range.mpr (by omega))) u
    (List.mem_range.mpr (by omega)))
  rwa [Nat.add_sub_of_le hb] at hd
private theorem nw7A : naj4 0 = true :=Kq
private theorem nw7D : naj4 14 = true :=Kq
private theorem nw7O : naj4 28 = true :=Kq
private theorem nw7T : naj4 42 = true :=Kq
private theorem nw7U : naj4 56 = true :=Kq
private theorem nw7V : naj4 70 = true :=Kq
private theorem nw7W : naj4 84 = true :=Kq
private theorem nw7X : naj4 98 = true :=Kq
private theorem nw7B : naj4 112 = true :=Kq
private theorem nw7C : naj4 126 = true :=Kq
private theorem nw7E : naj4 140 = true :=Kq
private theorem nw7F : naj4 154 = true :=Kq
private theorem nw7G : naj4 168 = true :=Kq
private theorem nw7H : naj4 182 = true :=Kq
private theorem nw7I : naj4 196 = true :=Kq
private theorem nw7J : naj4 210 = true :=Kq
private theorem nw7K : naj4 224 = true :=Kq
private theorem nw7L : naj4 238 = true :=Kq
private theorem nw7M : naj4 252 = true :=Kq
private theorem nw7N : naj4 266 = true :=Kq
private theorem nw7P : naj4 280 = true :=Kq
private theorem nw7Q : naj4 294 = true :=Kq
private theorem nw7R : naj4 308 = true :=Kq
private theorem nw7S : naj4 322 = true :=Kq
theorem naX7.step {b u : ℕ} (hb : b ≤ 335) (hu : u ≤ 145) :
    nbv4 b u := by
  by_cases h0 : b < 0+14
  · exact naj4.take nw7A (by omega) (by omega) hu
  by_cases h14 : b < 14+14
  · exact naj4.take nw7D (by omega) (by omega) hu
  by_cases h28 : b < 28+14
  · exact naj4.take nw7O (by omega) (by omega) hu
  by_cases h42 : b < 42+14
  · exact naj4.take nw7T (by omega) (by omega) hu
  by_cases h56 : b < 56+14
  · exact naj4.take nw7U (by omega) (by omega) hu
  by_cases h70 : b < 70+14
  · exact naj4.take nw7V (by omega) (by omega) hu
  by_cases h84 : b < 84+14
  · exact naj4.take nw7W (by omega) (by omega) hu
  by_cases h98 : b < 98+14
  · exact naj4.take nw7X (by omega) (by omega) hu
  by_cases h112 : b < 112+14
  · exact naj4.take nw7B (by omega) (by omega) hu
  by_cases h126 : b < 126+14
  · exact naj4.take nw7C (by omega) (by omega) hu
  by_cases h140 : b < 140+14
  · exact naj4.take nw7E (by omega) (by omega) hu
  by_cases h154 : b < 154+14
  · exact naj4.take nw7F (by omega) (by omega) hu
  by_cases h168 : b < 168+14
  · exact naj4.take nw7G (by omega) (by omega) hu
  by_cases h182 : b < 182+14
  · exact naj4.take nw7H (by omega) (by omega) hu
  by_cases h196 : b < 196+14
  · exact naj4.take nw7I (by omega) (by omega) hu
  by_cases h210 : b < 210+14
  · exact naj4.take nw7J (by omega) (by omega) hu
  by_cases h224 : b < 224+14
  · exact naj4.take nw7K (by omega) (by omega) hu
  by_cases h238 : b < 238+14
  · exact naj4.take nw7L (by omega) (by omega) hu
  by_cases h252 : b < 252+14
  · exact naj4.take nw7M (by omega) (by omega) hu
  by_cases h266 : b < 266+14
  · exact naj4.take nw7N (by omega) (by omega) hu
  by_cases h280 : b < 280+14
  · exact naj4.take nw7P (by omega) (by omega) hu
  by_cases h294 : b < 294+14
  · exact naj4.take nw7Q (by omega) (by omega) hu
  by_cases h308 : b < 308+14
  · exact naj4.take nw7R (by omega) (by omega) hu
  exact naj4.take nw7S (by omega) (by omega) hu
theorem naX7.mono {i j u v : ℕ} (h : i ≤ j) (g : u ≤ v)
    (hj : j ≤ 335) (hv : v ≤ 145) : naX7 i u ≤ naX7 j v := by
  refine le_trans (b:=naX7 j u) ?_ ?_
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      exact (ih (by omega)).trans (naX7.step hj (g.trans hv)).1
  induction v, g using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    exact (ih (by omega)).trans (naX7.step hj hv).2.1
theorem naC2.mono {b c u v : ℕ} (h : b ≤ c) (g : u ≤ v) :
    naC2 b u ≤ naC2 c v := by
  unfold naC2
  apply naX7.mono <;> omega
theorem naC2.take {b u : ℕ} (hb : b ≤ 335) (hu : u ≤ 145)
    (h : 13 ≤ b) (g : 3 ≤ u) (hs : u ≤ 3*b) (hd : u ≤ b+81) (hl : 4939 ≤ 35*b+118*u) :
    naj2 b u + 60000 ≤ naC2 b u + 200*b+1500*u ∧ 0 < naC2 b u := by
  unfold naC2
  rw [min_eq_right hb,min_eq_right hu]
  exact (naX7.step hb hu).2.2 h g hs hd hl
end Aster71.Layers
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
structure LinearBill19 where
 offset:ℤ
 b:ℤ
 u:ℤ
 x:ℤ
 y:ℤ
namespace LinearBill19
variable{a b c d j g A C D F B U:ℕ}{x y:ℚ}
def eval(G:LinearBill19)(j g B U:ℕ):ℤ:=
 naa8*(G.offset+G.b*j+G.u*g+G.x*B+G.y*U)
theorem combine(G:LinearBill19)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d)
  (hB:(B:ℚ)=x*A+y*D)(hU:(U:ℚ)=x*C+y*F):
  (G.eval j g B U:ℚ)=x*G.eval a b A C+y*G.eval c d D F:=by
 unfold eval
 push_cast
 rw[ha,hb,hB,hU]
 linear_combination -((naa8:ℚ)*G.offset)*hs
end LinearBill19
structure UnitBill19 where
 fee:LinearBill19
 tax:ℕ
namespace UnitBill19
open OnePlan19
def net(G:UnitBill19)(j g B U:ℕ)(z:ℚ):=
 (G.fee.eval j g B U:ℚ)-G.tax*(z+1)
structure Datum(G:UnitBill19) (V:Extent19) (p:nab6)
  (j g B U:ℕ)(z:ℚ):Prop where
 pos:0<z
 cap:z≤p.left
 chord:Chord19 (naE2 p.v j g p.s) (nad6 p.v j g p.s B U) 0
  (nad6 p.v j g p.s 144503 63003+p.eps) ((720/p.f)*z)
  (144500/V.b0+1) V.b1 (nad6 p.v j g p.s B U) (G.net j g B U z) p.slope
variable{G:UnitBill19}{R:LinearBill19}{V:Extent19}{p:nab6}
 {a b c d j g B U:ℕ}{x y z z₁ z₂:ℚ}
theorem Datum.mix{A C D F:ℕ}(h:Datum G V p a b A C z₁)(h':Datum G V p c d D F z₂)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d)
  (hB:(B:ℚ)=x*A+y*D)(hU:(U:ℚ)=x*C+y*F)
  (he:z=x*z₁+y*z₂)
  (hM:nad6 p.v j g p.s B U=x*nad6 p.v a b p.s A C+y*nad6 p.v c d p.s D F):
  Datum G V p j g B U z:=by
 have aux (t:ℚ):t=x*t+y*t:=by rw[←add_mul,hs,one_mul]
 constructor
 · rw[he]
   rcases hx.eq_or_lt with hx|hx
   · subst x
     rw[zero_add] at hs
     simpa[hs] using h'.pos
   exact add_pos_of_pos_of_nonneg (mul_pos hx h.pos) (mul_nonneg hy h'.pos.le)
 · rw[he]
   exact(add_le_add (mul_le_mul_of_nonneg_left h.cap hx)
    (mul_le_mul_of_nonneg_left h'.cap hy)).trans_eq (aux _).symm
 refine h.chord.mix h'.chord hx hy hs ?_ hM (aux _) ?_ ?_ hM ?_
 · unfold naE2
   dsimp only
   rw[ha,hb]
   ring
 · unfold nad6
   dsimp only
   rw[ha,hb]
   linear_combination aux p.eps
 · rw[he]
   ring
 apply le_of_eq
 unfold net
 rw[he,G.fee.combine hs ha hb hB hU]
 linear_combination -(G.tax:ℚ)*hs
theorem Datum.axis(h:Datum G V p a b B U (R.eval a b B U))
  (h':Datum G V p c d B U (R.eval c d B U))
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d):
  Datum G V p j g B U (R.eval j g B U):=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs ha hb (aux _) (aux _) (R.combine hs ha hb (aux _) (aux _)) ?_
 unfold nad6
 dsimp only
 rw[ha,hb]
 ring
theorem Datum.other(h:Datum G V p j g a b (R.eval j g a b))
  (h':Datum G V p j g c d (R.eval j g c d))
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(B:ℚ)=x*a+y*c)(hb:(U:ℚ)=x*b+y*d):
  Datum G V p j g B U (R.eval j g B U):=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs (aux _) (aux _) ha hb (R.combine hs (aux _) (aux _) ha hb) ?_
 unfold nad6
 dsimp only
 rw[ha,hb]
 ring
theorem Datum.segment(h:Datum G V p j g B U z₁)(h':Datum G V p j g B U z₂)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)(he:z=x*z₁+y*z₂):
  Datum G V p j g B U z:=by
 have aux (t:ℚ):t=x*t+y*t:=by rw[←add_mul,hs,one_mul]
 exact h.mix h' hx hy hs (aux _) (aux _) (aux _) (aux _) he (aux _)
end UnitBill19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
structure Reach19 where
 V:Extent19
 F:Extent19
 E:Extent19
namespace Reach19
variable(Q:Reach19)
def bMax:=min Q.F.b1 (Q.V.b1-Q.E.b0-1)
def uMax:=min Q.F.u1 (Q.V.u1-Q.E.u0-3)
def window:Extent19:=
 ⟨max Q.V.b0 (Q.E.b0+1+max Q.F.b0 ((4939-118*Q.uMax+34)/35)),
  max Q.V.u0 (Q.E.u0+3+max Q.F.u0 ((4939-35*Q.bMax+117)/118)),Q.V.b1,
  min Q.V.u1 (min (Q.E.u1+3*(Q.V.b1-Q.E.b0)) (Q.V.b1+Q.E.b1-Q.E.b0+81))⟩
def cap:=naC2 Q.bMax Q.uMax
def need:=nae2 Q.V.b0 Q.V.u0 (Q.E.u0-Q.E.b1+(Q.F.u0-Q.F.b1))
def lower(r:ℕ):LinearBill19:=
 if r%4=0 then ⟨144164-(Q.cap:ℤ),200,1500,-86,-521⟩
 else if r%4=1 then ⟨115239-(Q.cap:ℤ),200,1500,-180,-100⟩
 else if r%4=2 then ⟨(Q.need:ℤ)+60000-Q.cap,200,1500,-200,-1500⟩
 else ⟨nam3 Q.E.b0 Q.E.u0,0,0,0,0⟩
def upper(r:ℕ):LinearBill19:=
 if r<4 then ⟨naj2 Q.E.b1 Q.E.u1,0,0,0,0⟩
 else ⟨(naC2 Q.E.b1 Q.E.u1:ℤ)-60000,200,1500,0,0⟩
end Reach19
namespace UnitBill19
open OnePlan19
def stamp(G:UnitBill19)(V:Extent19)(p:nab6)
  (R:LinearBill19)(j g B U:ℕ):Prop:=
 let n:=R.eval j g B U
 let a:=G.fee.eval j g B U-G.tax*(n+1)
 let k:=netM18 p.v j g p.s B U
 let z:=netM18 p.v j g p.s 144503 63003+p.eps
 let h:=netH18 p.v j g p.s
 0<n∧n≤p.left∧0≤a ∧
  naY8 h k 0 z (720*n.toNat) p.f (144500/V.b0+1) a.toNat p.slope
variable{G:UnitBill19}{p:nab6}{R:LinearBill19}{E V:Extent19}
 {j g B U:ℕ}{wide:Bool}{Q:Reach19}
instance:Decidable (G.stamp V p R j g B U):=by unfold stamp;dsimp only;infer_instance
theorem of_nat{z:ℤ}(hz:0≤z):(z.toNat:ℚ)=(z:ℚ):=by
 rw[←Int.cast_natCast,Int.toNat_of_nonneg hz]
theorem stamp.sound(h:G.stamp V p R j g B U)(hs:33*p.v≤p.s):
  G.Datum V p j g B U (R.eval j g B U):=by
 obtain⟨hl,hr,ht,hc⟩:=h
 have hi:=hc.sound V.b1
 rw[Nat.cast_zero,of_nat ht,Nat.cast_mul,of_nat hl.le,Nat.cast_ofNat,
   Nat.cast_add,naX1 hs,nag6 hs,nag6 hs] at hi
 refine⟨Int.cast_pos.mpr hl,by exact_mod_cast hr,?_⟩
 unfold net
 rw[div_mul_eq_mul_div]
 push_cast at hi
 exact hi
def faces(G:UnitBill19)(E V:Extent19)(p:nab6)(R:LinearBill19):Prop:=
 OnePlan19.vertices E (fun j g=>OnePlan19.vertices V (fun B U=>G.stamp V p R j g B U))
instance:Decidable (G.faces E V p R):=by unfold faces;infer_instance
theorem faces.sound(h:G.faces E V p R)(he:E.has j g)(hv:V.has B U)
  (hs:33*p.v≤p.s):G.Datum V p j g B U (R.eval j g B U):=by
 obtain⟨h₁,h₂,h₃,h₄⟩:=h
 have aux {a b:ℕ} (hh:vertices V (fun B U=>G.stamp V p R a b B U)):
   G.Datum V p a b B U (R.eval a b B U):=by
  obtain⟨p₀,p₁,p₂,p₃⟩:=hh
  have hd:vertices V (fun B U=>G.Datum V p a b B U (R.eval a b B U)):=
   ⟨p₀.sound hs,p₁.sound hs,p₂.sound hs,p₃.sound hs⟩
  exact hd.all (fun ha hb=>Datum.other ha hb) hv
 have hd:vertices E (fun j g=>G.Datum V p j g B U (R.eval j g B U)):=
  ⟨aux h₁,aux h₂,aux h₃,aux h₄⟩
 exact hd.all (fun ha hb=>Datum.axis ha hb) he
def grant(G:UnitBill19)(Q:Reach19)(p:nab6)(wide:Bool):Prop:=
 let E:=Q.E
 let V:=Q.window
 let k:=netM18 p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=netM18 p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 (na2z p.s p.v p.f p.rate wide∨na0i E.b1 E.u1 p.s p.v p.f p.rate ∨
  (p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
   (p.f=118023^2∨E.b1≤251∧p.f=7766500000))) ∧
 0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.eps ∧
  p.rate*y*a*min (6*(720*(p.left+1))+3*k*p.f) (12*(720*(p.left+1))+k*p.f)
   ≤ p.eps^2*p.f*(q*6*p.f) ∧
  G.faces E V p (Q.lower p.right)∧G.faces E V p (Q.upper p.right)
instance:Decidable (G.grant Q p wide):=by unfold grant;dsimp only;infer_instance
theorem grant.ticket(h:G.grant Q p wide)(he:Q.E.has j g)
  (hp:nae3 540 235 j g 0 0 0≤187475410):
  naF7 j g p.s p.v p.f p.rate wide:=by
 obtain⟨_,hb,_,hu⟩:=he
 rcases h.1 with hw|hc|⟨hr,hb',hu',hf⟩
 · exact .inr ⟨hp,.inl hw⟩
 · obtain⟨hr,hg,he,hb',hu',hB⟩:=hc
   exact .inr ⟨hp,.inr ⟨hr,hb.trans hg,he,by omega,by omega,hB⟩⟩
 · refine .inl ⟨hr,by omega,h.2.2.1,by omega,?_⟩
   exact hf.imp_right fun h=>⟨hb.trans h.1,h.2,.inr hp⟩
def select(G:UnitBill19)(Q:Reach19)(a:ℕ):Prop:=
 G.grant Q (naA0 a) false ∧
  (if a >>> 295=0 then (naA0 a).rate=118023
   else G.grant Q (naA0 (a >>> 295)) true)
instance (a:ℕ):Decidable (G.select Q a):=by unfold select;infer_instance
theorem select.take{a:ℕ}(h:G.select Q a)(wide:Bool):
  ∃p:nab6,G.grant Q p wide:=by
 obtain⟨h,f⟩:=h
 cases wide
 · exact⟨_,h⟩
 split at f
 · refine⟨naA0 a,?_,h.2⟩
   rcases h.1 with hf|hn
   · have:=hf.1
     omega
   exact .inr hn
 exact⟨_,f⟩
end UnitBill19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace UnitBill19
variable{G:UnitBill19}{p:nab6}{Q:Reach19}{j g B U:ℕ}{wide:Bool}{m:ℚ}
def cleared(G:UnitBill19)(j g B U:ℕ)(m:ℚ):Prop:=
 ∀wide, ∃μ,μ+G.tax*m≤G.fee.eval j g B U∧nag3 wide j g B U 0 0 m μ
theorem grant.sound(h:G.grant Q p wide)(he:Q.E.has j g)(hv':Q.window.has B U)
  (hmin:0<Q.window.b0)(hp:Item19 j g m)
  (hlo:((Q.lower p.right).eval j g B U:ℚ)≤ m)
  (hhi:m≤((Q.upper p.right).eval j g B U:ℚ)):
  ∃μ,μ+G.tax*m≤G.fee.eval j g B U∧nag3 wide j g B U 0 0 m μ:=by
 let n:= ⌊m⌋₊
 let l:=(Q.lower p.right).eval j g B U
 let u:=(Q.upper p.right).eval j g B U
 have hn':m<(n:ℚ)+1:=Nat.lt_floor_add_one m
 have hnm:(n:ℚ)≤ m:=Nat.floor_le ((Nat.cast_nonneg _).trans hp.low)
 have hd₁:=(h.2.2.2.2.2.2.2.1).sound he hv' h.2.2.1
 have hd₂:=(h.2.2.2.2.2.2.2.2).sound he hv' h.2.2.1
 have hlpos:0≤l:=by exact_mod_cast hd₁.pos.le
 have hupos:0≤u:=by exact_mod_cast hd₂.pos.le
 have hh₁:(l.toNat:ℚ)≤ m:=(of_nat hlpos).le.trans hlo
 have hh₂:(n:ℚ)≤(u.toNat:ℚ):=hnm.trans (hhi.trans_eq (of_nat hupos).symm)
 obtain⟨x,y,hx,hy,hadd,hnc⟩:=na0H (Nat.le_floor hh₁) (Nat.cast_le.mp hh₂)
 rw[of_nat hlpos,of_nat hupos] at hnc
 obtain⟨hn,ht,h₀⟩:=hd₁.segment hd₂ hx hy hadd hnc
 have hl:=Nat.cast_pos (α:=ℚ) |>.mp hn
 have hu:=Nat.cast_le (α:=ℚ) |>.mp ht
 have hupp:=hp.pocket.upper hp.us hp.ux
 refine⟨G.net j g B U n,?_,n,p.s,p.v,p.f,p.rate,p.eps,hnm,h.ticket he hupp,?_⟩
 · unfold net
   linarith only[mul_le_mul_of_nonneg_left hn'.le (Nat.cast_nonneg G.tax)]
 intro box l hg
 obtain⟨_,hv,hs,hf,hr,her,hm,_⟩:=h
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/B≤144500/Q.window.b0:=Nat.div_le_div_left hb hmin
 have hc:=h₀.weaken le_rfl le_rfl (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ha:0≤(a:ℚ)/q:=by positivity
 refine⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · refine⟨Nat.cast_pos.mpr her,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (horizontalI hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact verticalI hq h₂
   rw[hg.mixed_eq,hg.mixed_eq,←nag6 hs,←nag6 hs]
   apply na2G hf hq
   have hg₁:=netM18.grow hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=netM18.grow hs he.2.1 he.2.2.2 hb' hw'
   refine le_trans ?_ hm
   change p.rate*netM18 p.v j g p.s 144503 63003*a*_≤_
   gcongr
 have hzero:nad6 p.v j g p.s 0 0=0:=by simp[nad6]
 rw[hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq,hzero,Nat.zero_add]
 intro J
 exact hc.valid
end UnitBill19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
theorem nae2.second{B U:ℕ}(hB:B≤335)(hU:U≤145)(D:ℕ):
  55239+20*B+1400*U≤nae2 B U D:=by
 unfold nae2
 dsimp only
 split_ifs<;>omega
structure Duo19(j g c v B U:ℕ) (t t':ℚ):Prop where
 first:Item19 j g t
 second:Item19 c v t'
 width:j+c+1≤B
 weight:g+v+3≤U
 law:U-g-v≤3*(B-j-c)
 slack:g-j+(v-c)+(U-g-v-(B-j-c))≤81
 maxB:B≤335
 maxU:U≤145
 mass:((naa8*nae2 B U (g-j+(v-c)):ℕ):ℚ) ≤
  t+t'+(naf4 200 1500 (B-j-c) (U-g-v):ℚ)
def Reach19.contains(Q:Reach19)(j g c v B U:ℕ):Prop:=
 Q.V.has B U∧Q.E.has j g∧Q.F.has c v
namespace Duo19
variable{Q:Reach19}{j g c v B U:ℕ}{t t':ℚ}
theorem crop(h:Duo19 j g c v B U t t')(w:Q.contains j g c v B U):
  c≤Q.bMax∧v≤Q.uMax:=by
 have hb:=h.width
 have hu:=h.weight
 obtain⟨⟨_,hx,_,hy⟩,⟨ha,_,hr,_⟩,⟨_,hc,_,hv⟩⟩:=w
 exact⟨le_min hc (by omega),le_min hv (by omega)⟩
theorem window(h:Duo19 j g c v B U t t')(w:Q.contains j g c v B U):
  Q.window.has B U:=by
 have hb:=h.width
 have hu:=h.weight
 have hs:=h.slack
 have hl:=h.law
 have hm:=h.second.line
 have hv:=h.second.ux
 obtain⟨hmax,hmay⟩:=h.crop w
 obtain⟨⟨hx,hX,hy,hY⟩,⟨ha,hb',hr,ht⟩,⟨hc,_,hv',_⟩⟩:=w
 have hr':(4939-118*Q.uMax+34)/35≤c:=by omega
 have ht':(4939-35*Q.bMax+117)/118≤v:=by omega
 unfold Reach19.window Extent19.has
 dsimp only
 exact⟨max_le hx (by omega),hX,max_le hy (by omega),le_min hY (le_min (by omega) (by omega))⟩
def reserve(j g c v B U:ℕ):=
 naj2 c v+(200*(B-j-c)+1500*(U-g-v))
theorem reserve_cap(h:Duo19 j g c v B U t t')(w:Q.contains j g c v B U):
  reserve j g c v B U+60000≤Q.cap+200*(B-j)+1500*(U-g)∧0<Q.cap:=by
 have hb:=h.width
 have hu:=h.weight
 have hs:=h.slack
 have hB:=h.maxB
 have hU:=h.maxU
 obtain⟨h₀,h₁⟩:=naC2.take (show c≤335 by omega) (show v≤145 by omega)
  h.second.large h.second.us h.second.ux (by omega) h.second.line
 have hx:naC2 c v≤Q.cap:=naC2.mono (h.crop w).1 (h.crop w).2
 unfold reserve
 omega
theorem projected(h:Duo19 j g c v B U t t'):
  ((naa8*nae2 B U (g-j+(v-c)):ℕ):ℚ) ≤
   t+((naa8*reserve j g c v B U:ℕ):ℚ):=by
 refine h.mass.trans ?_
 unfold naf4 reserve
 rw[Nat.mul_add naa8 (naj2 c v),Nat.cast_add,←add_assoc]
 exact add_le_add (add_le_add le_rfl h.second.cap) le_rfl
theorem need(h:Duo19 j g c v B U t t')(w:Q.contains j g c v B U):
  Q.need≤nae2 B U (g-j+(v-c)):=by
 obtain⟨⟨hx,_,hy,_⟩,⟨_,hb,hu,_⟩,⟨_,hc,hv,_⟩⟩:=w
 exact nae2.mono hx hy (by omega)
theorem lower(h:Duo19 j g c v B U t t')(w:Q.contains j g c v B U)(r:ℕ):
  ((Q.lower r).eval j g B U:ℚ)≤t:=by
 have hb:=h.width
 have hu:=h.weight
 have hz:=(h.reserve_cap w).1
 have h₀:=nae2.base h.maxB h.maxU (g-j+(v-c))
 have h₁:=nae2.second h.maxB h.maxU (g-j+(v-c))
 have h₂:=h.need w
 have ha:=w.2.1.1
 have hr:=w.2.1.2.2.1
 have hs:nam3 Q.E.b0 Q.E.u0≤nam3 j g:=by unfold nam3;omega
 by_cases hn:r%4=3
 · refine le_trans ?_ h.first.low
   unfold Reach19.lower LinearBill19.eval
   simp[hn]
   norm_cast
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   omega
 have he:(Q.lower r).eval j g B U ≤
   (naa8:ℤ)*((nae2 B U (g-j+(v-c)):ℤ)-reserve j g c v B U):=by
  unfold Reach19.lower LinearBill19.eval
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split_ifs<;>dsimp only<;>omega
 have hq:=Int.cast_le (R:=ℚ) |>.mpr he
 have hp:=h.projected
 push_cast at hq hp
 linarith only[hq,hp]
theorem upper(h:Duo19 j g c v B U t t')(w:Q.contains j g c v B U)(r:ℕ):
  t≤((Q.upper r).eval j g B U:ℚ):=by
 have hb:=h.width
 have hu:=h.weight
 have hs:=h.slack
 have hB:=h.maxB
 have hU:=h.maxU
 obtain⟨h₀,h₁⟩:=naC2.take (show j≤335 by omega) (show g≤145 by omega)
  h.first.large h.first.us h.first.ux (by omega) h.first.line
 have hx:=naC2.mono w.2.1.2.1 w.2.1.2.2.2
 have hy:=naj2.mono w.2.1.2.1 w.2.1.2.2.2
 refine h.first.cap.trans ?_
 rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
 unfold Reach19.upper LinearBill19.eval
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 split_ifs<;>dsimp only<;>omega
end Duo19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
def Reach19.feasible(Q:Reach19):Prop:=
 let x:=Q.V.b1
 let y:=Q.window.u1
 let E:=Q.E
 let F:=Q.F
 E.b0≤E.b1∧E.u0≤E.u1∧E.u0≤3*E.b1∧E.u0≤E.b1+81 ∧
 E.u0-E.b1+(F.u0-F.b1)≤81∧E.u0-E.b1+(Q.V.u0-E.u1-(x-E.b0))≤81 ∧
 Q.V.u0≤3*(x-E.b0)+E.u1∧4939≤35*E.b1+118*E.u1 ∧
 E.b0+F.b0+1≤x∧E.u0+F.u0+3≤Q.V.u1 ∧
 4939+389≤35*(x-E.b0)+118*(Q.V.u1-E.u0)∧0<Q.cap ∧
 Q.window.b0≤x∧Q.window.u0≤y ∧
 nam3 E.b0 E.u0≤naj2 E.b1 E.u1 ∧
 max Q.need (max (84164+114*x+979*y) (55239+20*x+1400*y))+60000 ≤
  naj2 E.b1 E.u1+200*(x-E.b0)+1500*(y-E.u0)+Q.cap
instance (Q:Reach19):Decidable Q.feasible:=by unfold Reach19.feasible;dsimp only;infer_instance
variable{Q:Reach19}{j g c v B U:ℕ}{t t':ℚ}{G:UnitBill19}{V F E:Extent19}
theorem Duo19.feasible(h:Duo19 j g c v B U t t')(w:Q.contains j g c v B U):
  Q.feasible:=by
 have hh:=h.first.cap.trans (Nat.cast_le.mpr
  (Nat.mul_le_mul_left naa8 (naj2.mono w.2.1.2.1 w.2.1.2.2.2)))
 have hz:=Nat.le_of_mul_le_mul_left (Nat.cast_le.mp (h.first.low.trans hh))
  (show 0<naa8 by decide)
 have ht:=h.projected.trans (add_le_add hh le_rfl)
 rw[←Nat.cast_add,Nat.cast_le,←Nat.mul_add] at ht
 have hp:=Nat.le_of_mul_le_mul_left ht (show 0<naa8 by decide)
 have h₀:=nae2.base h.maxB h.maxU (g-j+(v-c))
 have h₁:=nae2.second h.maxB h.maxU (g-j+(v-c))
 have h₂:=h.need w
 have hb:=h.width
 have hu:=h.weight
 have hs:=h.slack
 have hl:=h.law
 have hq:=h.first.line
 have hq':=h.second.line
 have hg:=h.first.ux
 have hv:=h.second.ux
 obtain⟨hr,hr'⟩:=h.reserve_cap w
 obtain⟨hx',_,hy',hY'⟩:=h.window w
 obtain⟨⟨hx,hX,hy,hY⟩,⟨ha,hb',hi,hk⟩,⟨hc,hd,hv',hf⟩⟩:=w
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,hr',hx'.trans hX,hy'.trans hY',?_,?_⟩
 · unfold nam3 at *
   omega
 omega
namespace UnitBill19
def audit(G:UnitBill19)(V F E:Extent19)(pay:Bool):Grade19→Bool
 | .skip=> !decide (Reach19.feasible ⟨V,F,E⟩)
 | .pay a=>pay && decide (G.select ⟨V,F,E⟩ a)
 | .fork u l r=>G.audit V F (E.chop u false) pay l && G.audit V F (E.chop u true) pay r
theorem audit.sound{s:Grade19}{pay:Bool}
  (h:G.audit V F E pay s=true)(hp:Duo19 j g c v B U t t')
  (hv:V.has B U)(hf:F.has c v)(he:E.has j g):
  pay=true∧G.cleared j g B U t:=by
 induction s generalizing E with
 | skip=>
  have h':=hp.feasible (Q:=⟨V,F,E⟩) ⟨hv,he,hf⟩
  simp[audit,h'] at h
 | pay a=>
  simp only[audit,Bool.and_eq_true,decide_eq_true_eq] at h
  have hw:Reach19.contains ⟨V,F,E⟩ j g c v B U:=⟨hv,he,hf⟩
  refine⟨h.1,fun wide=> ?_⟩
  obtain⟨p,hp'⟩:=h.2.take wide
  exact hp'.sound he (hp.window hw) (by unfold Reach19.window;dsimp only;omega)
   hp.first (hp.lower hw p.right) (hp.upper hw p.right)
 | fork u _ _ hl hr=>
  simp only[audit,Bool.and_eq_true] at h
  rcases he.chop u with hx|hx
  · exact hl h.1 hx
  exact hr h.2 hx
end UnitBill19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
structure TwoPlan19 where
 s:ℕ
 t:ℕ
 d:ℕ
 v:ℤ
 w:ℤ
 h:ℕ
 a:ℤ
 c:ℤ
 mode:Bool
namespace TwoPlan19
variable(G:TwoPlan19)(V:Extent19)
def start:=if G.mode then 55239 else 84164
def bx:=if G.mode then 20 else 114
def uy:=if G.mode then 1400 else 979
def base(x y:ℕ):=G.start+G.bx*x+G.uy*y
def left:UnitBill19:=
 ⟨⟨G.v+G.a*V.b1+G.c*V.u1,G.s,G.t,-G.a,-G.c⟩,G.d⟩
def right:UnitBill19:=
 let q:=(G.s:ℤ)-G.bx*G.d-G.a
 let r:=(G.t:ℤ)-G.uy*G.d-G.c
 ⟨⟨G.w+q*V.b1+r*V.u1,G.s,G.t,-q,-r⟩,G.d⟩
def residual:OnePlan19:=⟨200,1500,G.s-200*G.d,G.t-(1500*G.d+G.h)⟩
def enough:Prop:=
 200*G.d≤G.s∧1500*G.d+G.h≤G.t ∧
 (nae3 144500 63000 V.b0 V.u0 0 0 0:ℤ)+naa8*
  ((G.s:ℤ)*V.b1+G.t*V.u1+G.v+G.w-G.d*G.base V.b1 V.u1-3*G.h)≤nag5
instance:Decidable (G.enough V):=by unfold enough;infer_instance
theorem base_le{x y:ℕ}(hx:x≤335)(hy:y≤145)(D:ℕ):
  G.base x y≤nae2 x y D:=by
 unfold base start bx uy
 split
 · exact nae2.second hx hy D
 · exact nae2.base hx hy D
variable{V G}{j g c v b u D:ℕ}{t t' z μ μ' ν:ℚ}
theorem enough.sound(h:G.enough V)(hv:V.has (j+c+b) (g+v+u))
  (hB:j+c+b≤335)(hU:g+v+u≤145)(hw:3≤u)
  (hp:0<V.b0)(hp':0<V.u0)
  (hm:((naa8*nae2 (j+c+b) (g+v+u) D:ℕ):ℚ)≤t+t'+z)
  (hz:z≤(naf4 200 1500 b u:ℚ))
  (hμ:μ+G.d*t≤(G.left V).fee.eval j g (j+c+b) (g+v+u))
  (hμ':μ'+G.d*t'≤(G.right V).fee.eval c v (j+c+b) (g+v+u))
  (hν:ν≤(G.residual.cost b u:ℚ)):
  (nae3 144500 63000 (j+c+b) (g+v+u) 0 0 0:ℚ)+μ+μ'+ν≤nag5:=by
 have ho:nae3 144500 63000 (j+c+b) (g+v+u) 0 0 0 ≤
   nae3 144500 63000 V.b0 V.u0 0 0 0:=by
  rw[nal6 (hp.trans_le hv.1) (hp'.trans_le hv.2.2.1),nal6 hp hp']
  exact naR7 _ _ _ _ _ _ hv.1 hv.2.2.1
 have h₀:=Nat.cast_le (α:=ℚ) |>.mpr ho
 have h₁:=mul_le_mul_of_nonneg_left
  ((Nat.cast_le.mpr (Nat.mul_le_mul_left naa8 (G.base_le hB hU D))).trans hm)
  (Nat.cast_nonneg G.d)
 have h₂:=mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg G.d)
 have h₃:=mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr hw)
  (mul_nonneg (Nat.cast_nonneg naa8) (Nat.cast_nonneg G.h))
 have h₄:=Int.cast_le (R:=ℚ) |>.mpr h.2.2
 unfold naf4 at h₂
 unfold base at h₁ h₄
 dsimp only[left,right,LinearBill19.eval] at hμ hμ'
 dsimp only[residual,OnePlan19.cost] at hν
 rw[Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.1,
  Nat.cast_sub h.2.1] at hν
 push_cast at h₁ h₂ h₃ h₄ hμ hμ' hν
 linarith only[h₀,h₁,h₂,h₃,h₄,hμ,hμ',hν]
end TwoPlan19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
universe l
variable{α:Type l}{S:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E F V:Extent19}{j g c v B U:ℕ}{t t':ℚ}
structure TwoMix19(j g c v:ℕ) (t t':ℚ) (S:Finset α) (b u:α→ℕ) (m:α→ℚ):Prop where
 nonempty:S.Nonempty
 hB:j+c+(∑i∈S,b i)≤335
 hU:g+v+(∑i∈S,u i)≤145
 hD:g-j+(v-c)+(∑i∈S,(u i-b i))≤81
 first:Item19 j g t
 second:Item19 c v t'
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(naf4 200 1500 (b i) (u i):ℚ)
 mass:((naa8*nae2 (j+c+∑i∈S,b i) (g+v+∑i∈S,u i)
  (g-j+(v-c)+∑i∈S,(u i-b i)):ℕ):ℚ)≤t+t'+∑i∈S,m i
def na5I(wide:Bool)(j g c v:ℕ)(t t':ℚ)(S:Finset α)
  (b u:α→ℕ)(m:α→ℚ):Prop:=
 let B:=j+c+∑i∈S,b i
 let U:=g+v+∑i∈S,u i
 ∃(μ μ':ℚ) (ν:α→ℚ),(nae3 144500 63000 B U 0 0 0:ℚ)+μ+μ'+(∑i∈S,ν i) ≤
  nag5∧nag3 wide j g B U 0 0 t μ∧nag3 wide c v B U 0 0 t' μ' ∧
  ∀i∈S,nag3 wide (b i) (u i) B U 0 0 (m i) (ν i)
namespace TwoMix19
variable{G:TwoPlan19}
theorem swap(h:TwoMix19 j g c v t t' S b u m):TwoMix19 c v j g t' t S b u m:=by
 refine⟨h.nonempty,?_,?_,?_,h.second,h.first,h.extra,?_⟩
 · rw[add_comm c j];exact h.hB
 · rw[add_comm v g];exact h.hU
 · rw[add_comm (v-c)];exact h.hD
 rw[add_comm c j,add_comm v g,add_comm (v-c),add_comm t' t]
 exact h.mass
theorem basic(h:TwoMix19 j g c v t t' S b u m):
  1≤ ∑i∈S,b i∧3≤ ∑i∈S,u i ∧
  (∑i∈S,u i)≤3*(∑i∈S,b i) ∧
  (∑i∈S,u i)≤(∑i∈S,b i) + ∑i∈S,(u i-b i):=by
 have hw:(∑i∈S,u i)≤3*(∑i∈S,b i):=by
  rw[mul_sum]
  exact sum_le_sum fun j hj=>(h.extra j hj).1.ux
 obtain⟨i,hi⟩:=h.nonempty
 have hn:=(h.extra i hi).1.us.trans (single_le_sum
  (f:=u) (fun _ _=>Nat.zero_le _) hi)
 refine⟨by omega,hn,hw,?_⟩
 rw[←sum_add_distrib]
 exact sum_le_sum fun j hj=>by omega
theorem price(h:TwoMix19 j g c v t t' S b u m):
  ∑i∈S,m i≤(naf4 200 1500 (∑i∈S,b i) (∑i∈S,u i):ℚ):=by
 have hh:=sum_le_sum (s:=S) fun i hi=>(h.extra i hi).2
 unfold naf4 at *
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hh
 exact hh
theorem duo(h:TwoMix19 j g c v t t' S b u m):
  Duo19 j g c v (j+c+∑i∈S,b i) (g+v+∑i∈S,u i) t t':=by
 obtain⟨ha,hc,hx,hz⟩:=h.basic
 have hd:=h.hD
 refine⟨h.first,h.second,by omega,by omega,by omega,by omega,h.hB,h.hU,?_⟩
 rw[show j+c+(∑i∈S,b i)-j-c= ∑i∈S,b i by omega,
  show g+v+(∑i∈S,u i)-g-v= ∑i∈S,u i by omega]
 refine le_trans ?_ (h.mass.trans (add_le_add le_rfl h.price))
 exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (nae2.mono le_rfl le_rfl (Nat.le_add_right _ _)))
theorem close(h:TwoMix19 j g c v t t' S b u m)
  (hv:V.has (j+c+∑i∈S,b i) (g+v+∑i∈S,u i))(he:E.has j g)(hf:F.has c v)
  (wide:Bool){s l r:Grade19}{pay:Bool}(hp:0<V.b0)(hp':0<V.u0)
  (hs:(G.left V).audit V F E pay s=true)
  (ht:pay=true→(G.right V).audit V E F pay r=true ∧
    G.enough V∧G.residual.auditS V naD1 l=true):na5I wide j g c v t t' S b u m:=by
 classical
 obtain⟨hpay,hclear⟩:=UnitBill19.audit.sound hs h.duo hv hf he
 obtain⟨hr,hbudget,hminor⟩:=ht hpay
 have h':=h.swap.duo
 rw[add_comm c j,add_comm v g] at h'
 obtain⟨_,hclear'⟩:=UnitBill19.audit.sound hr h' hv he hf
 obtain⟨μ,hμ,h₁⟩:=hclear wide
 obtain⟨μ',hμ',h₂⟩:=hclear' wide
 have aux (i) (hi:i∈S):=
  OnePlan19.auditS.sound hminor (h.extra i hi).1 hv (h.extra i hi).1.extent hp wide
 choose! ν hν h₃ using aux
 refine⟨μ,μ',ν,?_,h₁,h₂,h₃⟩
 have hg:=sum_le_sum hν
 unfold OnePlan19.cost at hg
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hg
 exact hbudget.sound hv h.hB h.hU h.basic.2.1 hp hp' h.mass h.price hμ hμ' hg
end TwoMix19
def nac4(V E F:Extent19):Prop:=
 ∀{α:Type*} {S:Finset α} {b u:α→ℕ} {m:α→ℚ} {j g c v:ℕ} {t t':ℚ},
  TwoMix19 j g c v t t' S b u m→c≤j →
  V.has (j+c+∑i∈S,b i) (g+v+∑i∈S,u i)→E.has j g→F.has c v →
  ∀wide,na5I wide j g c v t t' S b u m
theorem nac4.audit(G:TwoPlan19)(s r l:Grade19)(pay:Bool)
  (hh:0<V.b0∧0<V.u0∧(G.left V).audit V F E pay s=true ∧
    (pay=true→(G.right V).audit V E F pay r=true∧G.enough V ∧
     G.residual.auditS V naD1 l=true)):
  nac4 V E F:=
 fun hm _ hv he hf wide=>TwoMix19.close hm hv he hf wide hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
theorem nac4.fuse{V₀ V₁ E₀ E₁ F₀ F₁:Extent19}(a:nac4.{l} V₀ E₀ F₀)
  (b:nac4.{l} V₁ E₁ F₁)
  (h:∀j g c v x y,c≤j→j+c+1≤x→ g+v+3≤y →
    g≤3*j→v≤3*c→ g≤j+81→v≤c+81 →
    4939≤35*j+118*g→4939≤35*c+118*v →
    V.has x y→E.has j g→F.has c v →
    (V₀.has x y∧E₀.has j g∧F₀.has c v)∨(V₁.has x y∧E₁.has j g∧F₁.has c v)):
  nac4.{l} V E F:=by
 intro α S b' u m j g c v t t' p hz hv he hf
 have hd:=p.hD
 rcases h _ _ _ _ _ _ hz p.duo.width p.duo.weight p.first.ux p.second.ux
  (by omega) (by omega) p.first.line p.second.line hv he hf with ⟨hv',he',hf'⟩|⟨hv',he',hf'⟩
 · exact a p hz hv' he' hf'
 exact b p hz hv' he' hf'
theorem TwoMix19.reduce(h:TwoMix19 j g c v t t' S b u m)
  (a:nac4.{l} ⟨27,9,335,145⟩ ⟨13,3,321,139⟩ ⟨13,3,321,139⟩)
  (wide:Bool):na5I wide j g c v t t' S b u m:=by
 have hj:=h.first.large
 have hg:=h.first.us
 have hc:=h.second.large
 have hv:=h.second.us
 have hB:=h.hB
 have hU:=h.hU
 obtain⟨hx,hy,_⟩:=h.basic
 rcases le_total c j with h₀|h₀
 · exact a (S:=S) (b:=b) (u:=u) (m:=m) h h₀ (by unfold Extent19.has;dsimp only;omega)
    (by unfold Extent19.has;dsimp only;omega) (by unfold Extent19.has;dsimp only;omega) wide
 obtain⟨μ,μ',ν,ha,h₁,h₂,h₃⟩:=a (S:=S) (b:=b) (u:=u) (m:=m) h.swap h₀ (by unfold Extent19.has;dsimp only;omega)
  (by unfold Extent19.has;dsimp only;omega) (by unfold Extent19.has;dsimp only;omega) wide
 rw[add_comm c j,add_comm v g] at ha h₁ h₂ h₃
 exact⟨μ',μ,ν,by rw[add_right_comm _ μ' μ];exact ha,h₂,h₁,h₃⟩
end Aster71.Layers
end
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace UnitBill19
variable{G:UnitBill19}{p:nab6}{R:LinearBill19}{E V:Extent19}
 {j g B U:ℕ}{wide:Bool}{m:ℚ}
def single(G:UnitBill19)(E V:Extent19)(p:nab6)(R:LinearBill19):Prop:=
 let k:=netM18 p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=netM18 p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.eps ∧
  p.rate*y*a*min (6*(720*(p.left+1))+3*k*p.f) (12*(720*(p.left+1))+k*p.f)
   ≤ p.eps^2*p.f*(q*6*p.f)∧G.faces E V p R
instance:Decidable (G.single E V p R):=by unfold single;dsimp only;infer_instance
theorem single.sound(h:G.single E V p R)(he:E.has j g)(hv':V.has B U)
  (hmin:0<V.b0)(hk:G.tax=0)
  (hlo:(R.eval j g B U:ℚ)≤ m)(hT:naF7 j g p.s p.v p.f p.rate wide):
  nag3 wide j g B U 0 0 m (G.fee.eval j g B U):=by
 let n:=(R.eval j g B U).toNat
 obtain⟨hv,hs,hf,hr,her,hm,hd⟩:=h
 obtain⟨hn,ht,h₀⟩:=hd.sound he hv' hs
 have hlpos:0≤R.eval j g B U:=by exact_mod_cast hn.le
 have hnq:(n:ℚ)=R.eval j g B U:=of_nat hlpos
 rw[←hnq] at hn ht h₀
 simp only[UnitBill19.net,hk,Nat.cast_zero,zero_mul,sub_zero] at h₀
 have hl:=Nat.cast_pos (α:=ℚ) |>.mp hn
 have hu:=Nat.cast_le (α:=ℚ) |>.mp ht
 refine⟨n,p.s,p.v,p.f,p.rate,p.eps,hnq.le.trans hlo,hT,?_⟩
 intro box l hg
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/B≤144500/V.b0:=Nat.div_le_div_left hb hmin
 have hc:=h₀.weaken le_rfl le_rfl (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ha:0≤(a:ℚ)/q:=by positivity
 refine⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · refine⟨Nat.cast_pos.mpr her,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (horizontalI hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact verticalI hq h₂
   rw[hg.mixed_eq,hg.mixed_eq,←nag6 hs,←nag6 hs]
   apply na2G hf hq
   have hg₁:=netM18.grow hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=netM18.grow hs he.2.1 he.2.2.2 hb' hw'
   refine le_trans ?_ hm
   change p.rate*netM18 p.v j g p.s 144503 63003*a*_≤_
   gcongr
 have hzero:nad6 p.v j g p.s 0 0=0:=by simp[nad6]
 rw[hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq,hzero,Nat.zero_add]
 intro J
 exact hc.valid
def primary(G:UnitBill19)(E V:Extent19)(p:nab6)
  (R:ℕ→ LinearBill19)(wide:Bool):Prop:=
 (na2z p.s p.v p.f p.rate wide∨na0i E.b1 E.u1 p.s p.v p.f p.rate ∨
  (p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
   (p.f=118023^2∨E.b1≤251∧p.f=7766500000))) ∧
 ((p.right=0∨p.right=2)→36≤V.b0)∧G.single E V p (R p.right)
instance (R:ℕ→ LinearBill19):Decidable (G.primary E V p R wide):=by unfold primary;infer_instance
theorem primary.ticket{L:ℕ→ LinearBill19}(h:G.primary E V p L wide)
(he:E.has j g)
  (hp:nae3 540 235 j g 0 0 0≤187475410):
  naF7 j g p.s p.v p.f p.rate wide:=by
 obtain⟨_,hb,_,hu⟩:=he
 rcases h.1 with hw|hc|⟨hr,hb',hu',hf⟩
 · exact .inr ⟨hp,.inl hw⟩
 · obtain⟨hr,hg,he,hb',hu',hB⟩:=hc
   exact .inr ⟨hp,.inr ⟨hr,hb.trans hg,he,by omega,by omega,hB⟩⟩
 · refine .inl ⟨hr,by omega,h.2.2.2.1,by omega,?_⟩
   exact hf.imp_right fun h=>⟨hb.trans h.1,h.2,.inr hp⟩
def pick(G:UnitBill19)(E V:Extent19)(L:ℕ→ LinearBill19)(a:ℕ):Prop:=
 G.primary E V (naA0 a) L false ∧
  (if a >>> 295=0 then (naA0 a).rate=118023
  else G.primary E V (naA0 (a >>> 295)) L true)
instance (a:ℕ) (L:ℕ→ LinearBill19):Decidable (G.pick E V L a):=by unfold pick;infer_instance
theorem pick.take{a:ℕ}{L:ℕ→ LinearBill19}(h:G.pick E V L a)(wide:Bool):
  ∃p:nab6,G.primary E V p L wide:=by
 obtain⟨h,f⟩:=h
 cases wide
 · exact⟨_,h⟩
 split at f
 · refine⟨naA0 a,?_,h.2⟩
   rcases h.1 with hf|hn
   · have:=hf.1
     omega
   exact .inr hn
 exact⟨_,f⟩
def modest(G:UnitBill19)(E V:Extent19)(p:nab6)(R:LinearBill19):Prop:=
 G.single E V p R∧p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
  (p.f=118023^2∨(E.b1≤251∧p.f=7766500000∧0<E.b0∧0<E.u0 ∧
   naY9 E.b0 E.u0=true))
instance:Decidable (G.modest E V p R):=by unfold modest;infer_instance
theorem modest.ticket(hm:G.modest E V p R)(he:E.has j g)(wide:Bool):
  naF7 j g p.s p.v p.f p.rate wide:=by
 obtain⟨h,hR,hS,hV,hF⟩:=hm
 obtain⟨hb,hb₁,hu,hu₁⟩:=he
 refine .inl ⟨hR,by omega,h.2.1,by omega,?_⟩
 rcases hF with hf|⟨h₁,h₂,h₃,h₄,h₅⟩
 · exact .inl hf
 refine .inr ⟨hb₁.trans h₁,h₂,.inl ?_⟩
 unfold naY9 at *
 rw[decide_eq_true_eq,nal6 (h₃.trans_le hb) (h₄.trans_le hu)]
 rw[decide_eq_true_eq,nal6 h₃ h₄] at h₅
 exact(naR7 _ _ _ _ _ _ hb hu).trans h₅
end UnitBill19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
structure HighBand19 where
 lo:ℕ
 hi:ℕ
 u:ℕ
structure HighPlan19 where
 s:ℕ
 t:ℕ
 k:ℤ
 x:ℤ
 y:ℤ
def nau9(_b u:ℕ):=200*_b+1500*u+(if u≤31 then 19100 else if u≤32 then 22900 else 24126)
namespace HighBand19
variable(H:HighBand19)
def scope(V:Extent19):Extent19:=⟨13,3,V.b1-(H.u+2)/3,V.u1-H.u⟩
def band:Extent19:=⟨(H.u+2)/3,H.u,33,37⟩
def window(E V:Extent19):Extent19:=
 ⟨max V.b0 (E.b0+(H.u+2)/3),max V.u0 (E.u0+H.u),V.b1,
  min V.u1 (min (E.u1+3*(V.b1-E.b0)) (E.b1+(V.b1-E.b0)+81))⟩
def lower(E:Extent19)(r:ℕ):LinearBill19:=
 if r=0 then ⟨84794-(H.hi:ℤ),200,1500,-86,-521⟩
 else if r=1 then ⟨55239-(H.hi:ℤ),200,1500,-180,-100⟩
 else if r=2 then ⟨264939-3051*335-(H.hi:ℤ),200,1500,2851,-1500⟩
 else ⟨nam3 E.b0 E.u0,0,0,0,0⟩
def minor:LinearBill19:=⟨H.lo,200,1500,0,0⟩
structure Crown(H:HighBand19) (j g B U:ℕ) (m:ℚ):Prop where
 pocket:Item19 j g m
 width:j+(H.u+2)/3≤B
 weight:g+H.u≤U
 law:U-g≤3*(B-j)
 slack:g-j+(U-g-(B-j))≤81
 maxB:B≤335
 maxU:U≤145
 mass:((naa8*nae2 B U (g-j):ℕ):ℚ) ≤
  m+((naa8*(200*(B-j)+1500*(U-g)+H.hi):ℕ):ℚ)
def valid(V E:Extent19):Prop:=
 let x:=V.b1
 let y:=(H.window E V).u1
 E.b0≤E.b1∧E.u0≤E.u1∧E.b0+(H.u+2)/3≤x∧E.u0+H.u≤V.u1 ∧
 E.u0≤3*E.b1∧E.u0≤E.b1+81∧4939≤35*E.b1+118*E.u1 ∧
 E.u0-E.b1+(V.u0-E.u1-(V.b1-E.b0))≤81∧V.u0≤3*(V.b1-E.b0)+E.u1 ∧
 nam3 E.b0 E.u0≤naj2 E.b1 E.u1 ∧
 max (nae2 V.b0 V.u0 (E.u0-E.b1))
  (max (84164+114*x+979*y) (55239+20*x+1400*y)) ≤
  naj2 E.b1 E.u1+200*(x-E.b0)+1500*(y-E.u0)+H.hi
variable{H}{E V:Extent19}{j g B U r:ℕ}{m:ℚ}
instance:Decidable (H.valid V E):=by unfold valid;dsimp only;infer_instance
theorem Crown.window(h:H.Crown j g B U m)(hv:V.has B U)
  (he:E.has j g):(H.window E V).has B U:=by
 have hb:=h.width
 have hu:=h.weight
 have hx:=h.law
 have hd:=h.slack
 unfold HighBand19.window Extent19.has at *
 dsimp only
 exact⟨by omega,hv.2.1,by omega,by omega⟩
theorem Crown.valid(h:H.Crown j g B U m)
  (hv:V.has B U)(he:E.has j g):H.valid V E:=by
 have hh:=h.pocket.cap.trans (Nat.cast_le.mpr
  (Nat.mul_le_mul_left naa8 (naj2.mono he.2.1 he.2.2.2)))
 have hz:=Nat.le_of_mul_le_mul_left (Nat.cast_le.mp (h.pocket.low.trans hh))
  (show 0<naa8 by decide)
 have ht:=h.mass.trans (add_le_add hh le_rfl)
 rw[←Nat.cast_add,Nat.cast_le,←Nat.mul_add] at ht
 have hp:=Nat.le_of_mul_le_mul_left ht (show 0<naa8 by decide)
 have h₀:=nae2.base h.maxB h.maxU (g-j)
 have h₁:=nae2.second h.maxB h.maxU (g-j)
 have h₂:=nae2.mono hv.1 hv.2.2.1
  (show E.u0-E.b1≤g-j by obtain⟨_,hb,hu,_⟩:=he;omega)
 have hw:=(h.window hv he).2.2.2
 have hb:=h.width
 have hu:=h.weight
 have hq:=h.law
 have hd:=h.slack
 have hline:=h.pocket.line
 have hg:=h.pocket.ux
 obtain⟨ha,hb',hi,hk⟩:=hv
 obtain⟨hc,hd',hr,ht'⟩:=he
 exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
  by unfold nam3 at *;omega,by omega⟩
theorem Crown.bound(h:H.Crown j g B U m)(he:E.has j g)
  (hr:r=0∨r=2→36≤B):((H.lower E r).eval j g B U:ℚ)≤ m:=by
 have hb:=h.width
 have hu:=h.weight
 have hB:=h.maxB
 have hU:=h.maxU
 by_cases hn:r=0∨r=1∨r=2
 · have hz:(H.lower E r).eval j g B U≤(naa8:ℤ)*
     ((nae2 B U (g-j):ℤ)-(↑(200*(B-j)+1500*(U-g)+H.hi:ℕ))):=by
    unfold lower LinearBill19.eval
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold nae2
    dsimp only
    split_ifs<;>dsimp only<;>omega
   have hq:=Int.cast_le (R:=ℚ) |>.mpr hz
   have hp:=h.mass
   rw[Nat.cast_mul,Nat.cast_mul naa8] at hp
   rw[Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast] at hq
   linarith only[hq,hp]
 refine le_trans ?_ h.pocket.low
 rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
 unfold lower LinearBill19.eval
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 obtain⟨hi,_,hk,_⟩:=he
 split_ifs<;>dsimp only<;>unfold nam3 at *<;>omega
end HighBand19
namespace HighPlan19
variable(G:HighPlan19)(V W:Extent19)
def residual:OnePlan19:=⟨200,1500,G.s,G.t⟩
def available:ℤ:=
 ((nag5:ℤ)-nae3 144500 63000 W.b0 W.u0 0 0 0)/naa8
def main:UnitBill19:=
 ⟨⟨available W+G.k-G.x*V.b1-G.y*V.u1,G.s,G.t,G.x-G.s,G.y-G.t⟩,0⟩
def extra:UnitBill19:=
 ⟨⟨-G.k+G.x*V.b1+G.y*V.u1,G.s,G.t,-G.x,-G.y⟩,0⟩
end HighPlan19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace HighPlan19
variable{G:HighPlan19}{H:HighBand19}{E V W:Extent19}
 {j g c v B U:ℕ}{t t':ℚ}
def audit(G:HighPlan19)(H:HighBand19)(V E:Extent19)(pay:Bool):Grade19→Bool
 | .skip=> !decide (H.valid V E)
 | .pay a=>pay && decide ((G.main V (H.window E V)).pick E (H.window E V) (H.lower E) a)
 | .fork u l r=>G.audit H V (E.chop u false) pay l && G.audit H V (E.chop u true) pay r
theorem audit.sound{s:Grade19}{pay:Bool}
  (h:G.audit H V E pay s=true)(hp:H.Crown j g B U t)
  (hv:V.has B U)(he:E.has j g)(hz:0<V.b0)(hz':0<V.u0):
  pay=true∧ ∀wide, ∃W:Extent19,W.has B U∧0<W.b0∧0<W.u0 ∧
   nag3 wide j g B U 0 0 t ((G.main V W).fee.eval j g B U):=by
 induction s generalizing E with
 | skip=>
  have h':=hp.valid hv he
  simp[audit,h'] at h
 | pay a=>
  simp only[audit,Bool.and_eq_true,decide_eq_true_eq] at h
  have hw:=hp.window hv he
  have hm:0<(H.window E V).b0:=by unfold HighBand19.window;dsimp only;omega
  refine⟨h.1,fun wide=> ?_⟩
  obtain⟨p,hp'⟩:=h.2.take wide
  refine⟨_,hw,hm,by unfold HighBand19.window;dsimp only;omega,?_⟩
  exact hp'.2.2.sound he hw hm rfl (hp.bound he (fun h=>(hp'.2.1 h).trans hw.1))
   (hp'.ticket he (hp.pocket.pocket.upper hp.pocket.us hp.pocket.ux))
 | fork u _ _ hl hr=>
  simp only[audit,Bool.and_eq_true] at h
  rcases he.chop u with hx|hx
  · exact hl h.1 hx
  exact hr h.2 hx
def check(G:HighPlan19)(H:HighBand19)(V E:Extent19):Grade19→Bool
 | .skip=>decide (3*E.b1<E.u0)
 | .pay a=>decide ((G.extra V).modest E V (naA0 a) H.minor)
 | .fork u l r=>G.check H V (E.chop u false) l && G.check H V (E.chop u true) r
theorem check.sound{s:Grade19}(h:G.check H V E s=true)
  (hv:V.has B U)(he:E.has c v)(hz:0<V.b0)(ha:v≤3*c)
  (hl:((naa8*(200*c+1500*v+H.lo):ℕ):ℚ)≤t')(wide:Bool):
  nag3 wide c v B U 0 0 t' ((G.extra V).fee.eval c v B U):=by
 induction s generalizing E with
 | skip=>
  simp only[check,decide_eq_true_eq] at h
  obtain⟨_,hb,hu,_⟩:=he
  omega
 | pay a=>
  simp only[check,decide_eq_true_eq] at h
  refine h.1.sound he hv hz rfl (le_trans ?_ hl) (h.ticket he wide)
  rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
  unfold HighBand19.minor LinearBill19.eval
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only
  omega
 | fork u _ _ hl hr=>
  simp only[check,Bool.and_eq_true] at h
  rcases he.chop u with hx|hx
  · exact hl h.1 hx
  exact hr h.2 hx
theorem balance(G:HighPlan19)(V:Extent19){b u:ℕ}
  (hw:W.has (j+c+b) (g+v+u))(h₀:0<W.b0)(h₁:0<W.u0):
  (nae3 144500 63000 (j+c+b) (g+v+u) 0 0 0:ℚ) +
   ((G.main V W).fee.eval j g (j+c+b) (g+v+u):ℚ) +
   ((G.extra V).fee.eval c v (j+c+b) (g+v+u):ℚ) +
   (G.residual.cost b u:ℚ)≤nag5:=by
 have ho:nae3 144500 63000 (j+c+b) (g+v+u) 0 0 0 ≤
   nae3 144500 63000 W.b0 W.u0 0 0 0:=by
  rw[nal6 (h₀.trans_le hw.1) (h₁.trans_le hw.2.2.1),nal6 h₀ h₁]
  exact naR7 _ _ _ _ _ _ hw.1 hw.2.2.1
 have hx:available W*(naa8:ℤ) ≤
   (nag5:ℤ)-nae3 144500 63000 W.b0 W.u0 0 0 0:=
  Int.ediv_mul_le _ (show(naa8:ℤ)≠0 by decide)
 have hh:=Int.cast_le (R:=ℚ) |>.mpr hx
 rw[Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast] at hh
 simp only[main,extra,LinearBill19.eval,residual,OnePlan19.cost,
  Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Nat.cast_add,Nat.cast_mul]
 linarith only[hh,Nat.cast_le (α:=ℚ) |>.mpr ho]
end HighPlan19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
universe l
variable{α:Type l}{S:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E F V:Extent19}{j g c v B U:ℕ}{t t':ℚ}
structure HighMix19(j g c v:ℕ) (t t':ℚ) (S:Finset α) (b u:α→ℕ) (m:α→ℚ):Prop where
 hB:j+c+(∑i∈S,b i)≤335
 hU:g+v+(∑i∈S,u i)≤145
 hD:g-j+(v-c)+(∑i∈S,(u i-b i))≤81
 first:Item19 j g t
 second:Frugal19 c v t'
 dim:c≤33
 high:25≤v
 start:(naf4 200 1500 c v:ℚ)≤t'
 cap:t'≤((naa8*nau9 c v:ℕ):ℚ)
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(naf4 200 1500 (b i) (u i):ℚ)
 mass:((naa8*nae2 (j+c+∑i∈S,b i) (g+v+∑i∈S,u i)
  (g-j+(v-c)+∑i∈S,(u i-b i)):ℕ):ℚ)≤t+t'+∑i∈S,m i
variable{H:HighBand19}
def HighBand19.ready(H:HighBand19)(c v:ℕ)(t':ℚ):Prop:=
 H.u≤v∧((naa8*(200*c+1500*v+H.lo):ℕ):ℚ)≤t' ∧
  t'≤((naa8*(200*c+1500*v+H.hi):ℕ):ℚ)
namespace HighMix19
variable{G:HighPlan19}
theorem classify(h:HighMix19 j g c v t t' S b u m):
  (HighBand19.mk 0 19100 25).ready c v t' ∨
  (HighBand19.mk 19100 22900 32).ready c v t' ∨
  (HighBand19.mk 22900 24126 33).ready c v t':=by
 have hu:=h.cap
 unfold nau9 at hu
 rcases le_or_gt t' ((naa8*(200*c+1500*v+19100):ℕ):ℚ) with hh|hh
 · exact .inl ⟨h.high,h.start,hh⟩
 have h₀:31<v:=by
  by_contra! h₀
  rw[if_pos h₀] at hu
  exact hh.not_ge hu
 rw[if_neg h₀.not_ge] at hu
 rcases le_or_gt t' ((naa8*(200*c+1500*v+22900):ℕ):ℚ) with hy|hy
 · exact .inr (.inl ⟨h₀,hh.le,hy⟩)
 have h₁:32<v:=by
  by_contra! h₁
  rw[if_pos h₁] at hu
  exact hy.not_ge hu
 rw[if_neg h₁.not_ge] at hu
 exact .inr (.inr ⟨h₁,hy.le,hu⟩)
theorem crown(h:HighMix19 j g c v t t' S b u m)(hr:H.ready c v t'):
  H.Crown j g (j+c+∑i∈S,b i) (g+v+∑i∈S,u i) t:=by
 have hw:(∑i∈S,u i)≤3*(∑i∈S,b i):=by
  rw[mul_sum]
  exact sum_le_sum fun j hj=>(h.extra j hj).1.ux
 have hx:(∑i∈S,u i)≤(∑i∈S,b i) + ∑i∈S,(u i-b i):=by
  rw[←sum_add_distrib]
  exact sum_le_sum fun j hj=>by omega
 have hf:=h.second.ux
 have hd:=h.hD
 have ha:=hr.1
 refine⟨h.first,by omega,by omega,by omega,by omega,h.hB,h.hU,?_⟩
 have hh:=sum_le_sum (s:=S) fun i hi=>(h.extra i hi).2
 unfold naf4 at hh
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hh
 have h₁:=h.mass.trans (add_le_add (add_le_add le_rfl hr.2.2) hh)
 rw[add_assoc t,←Nat.cast_add,←Nat.mul_add] at h₁
 refine le_trans ?_ (h₁.trans (add_le_add le_rfl (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by omega)))))
 exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (nae2.mono le_rfl le_rfl (by omega)))
theorem close(h:HighMix19 j g c v t t' S b u m)(hr:H.ready c v t')
  (hv:V.has (j+c+∑i∈S,b i) (g+v+∑i∈S,u i))(wide:Bool)
  {s l r:Grade19}{pay:Bool}(hp:0<V.b0)(hp':0<V.u0)
  (hs:G.audit H V (H.scope V) pay s=true)
  (ht:pay=true→G.residual.auditS V naD1 l=true ∧
    G.check H V H.band r=true):na5I wide j g c v t t' S b u m:=by
 classical
 have h₁:=hr.1
 have h₂:=h.second.ux
 have he:(H.scope V).has j g:=by
  obtain⟨_,hx,_,hy⟩:=hv
  exact⟨h.first.large,by dsimp[HighBand19.scope];omega,
   h.first.us,by dsimp[HighBand19.scope];omega⟩
 have hf:H.band.has c v:=
  ⟨by dsimp[HighBand19.band];omega,h.dim,h₁,h.second.extent.2.2.2⟩
 obtain⟨hpay,hclear⟩:=HighPlan19.audit.sound hs (h.crown hr) hv he hp hp'
 obtain⟨hminor,hcheck⟩:=ht hpay
 obtain⟨W,hw,h₀,h₀',hμ⟩:=hclear wide
 have hμ':=HighPlan19.check.sound hcheck hv hf hp h₂ hr.2.1 wide
 have aux (i) (hi:i∈S):=
  OnePlan19.auditS.sound hminor (h.extra i hi).1 hv (h.extra i hi).1.extent hp wide
 choose! ν hν h₃ using aux
 refine⟨_,_,ν,?_,hμ,hμ',h₃⟩
 have hg:=sum_le_sum hν
 unfold OnePlan19.cost at hg
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hg
 exact(add_le_add le_rfl hg).trans (G.balance (j:=j) (g:=g) (c:=c) (v:=v) V hw h₀ h₀')
end HighMix19
def naa2(H:HighBand19)(V:Extent19):Prop:=
 ∀{α:Type*} {S:Finset α} {b u:α→ℕ} {m:α→ℚ} {j g c v:ℕ} {t t':ℚ},
  HighMix19 j g c v t t' S b u m→H.ready c v t' →
  V.has (j+c+∑i∈S,b i) (g+v+∑i∈S,u i)→ ∀wide,na5I wide j g c v t t' S b u m
theorem naa2.audit(G:HighPlan19)(s l r:Grade19)(pay:Bool)
  (hh:0<V.b0∧0<V.u0∧G.audit H V (H.scope V) pay s=true ∧
   (pay=true→G.residual.auditS V naD1 l=true∧G.check H V H.band r=true)):
  naa2 H V:=
 fun hm hr hv wide=>HighMix19.close hm hr hv wide hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
theorem naa2.fuse{V₀ V₁:Extent19}(a:naa2.{l} H V₀)(b:naa2.{l} H V₁)
  (h:∀x y,V.has x y→V₀.has x y∨V₁.has x y):naa2.{l} H V:=by
 intro α S b' u m j g c v t t' p hr hv
 rcases h _ _ hv with h₀|h₁
 · exact a p hr h₀
 exact b p hr h₁
theorem HighMix19.reduce(h:HighMix19 j g c v t t' S b u m)
  (a:naa2.{l} ⟨0,19100,25⟩ ⟨22,28,335,145⟩)
  (d:naa2.{l} ⟨19100,22900,32⟩ ⟨24,35,335,145⟩)
  (e:naa2.{l} ⟨22900,24126,33⟩ ⟨24,36,335,145⟩)
  (wide:Bool):na5I wide j g c v t t' S b u m:=by
 have hj:=h.first.large
 have hg:=h.first.us
 have hu:=h.second.ux
 rcases h.classify with hr | hr | hr
 · have hv:=hr.1
   exact a h hr ⟨by dsimp at *;omega,h.hB,by dsimp at *;omega,h.hU⟩ wide
 · have hv:=hr.1
   exact d h hr ⟨by dsimp at *;omega,h.hB,by dsimp at *;omega,h.hU⟩ wide
 · have hv:=hr.1
   exact e h hr ⟨by dsimp at *;omega,h.hB,by dsimp at *;omega,h.hU⟩ wide
end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable {h k k' c z d κ κ' σ t : ℚ} {N m N' m' : ℕ}

theorem Chord19.forward {c' : ℚ} (hc : Chord19 h k c z d N m κ σ t) (hk : c ≤ c')
    (ha : κ' ≤ κ) (hN : N' ≤ N) (hm : m' ≤ m) :
    Chord19 h k c' z d N' m' κ' σ t := by
  obtain ⟨a,hb,ha'⟩ := hc.bound
  refine ⟨hc.pos,hc.fee,a,⟨hb.1,?_⟩,?_⟩
  · intro e he hm'
    refine le_trans ?_ (hb.2 e he (hm'.trans hm))
    unfold bill
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hN) ?_)
    · refine sum_le_sum fun i hi => ?_
      unfold row
      refine sum_le_sum fun j hj => ?_
      unfold cell scaled
      exact div_le_div_of_nonneg_right
        (cube_mono (sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _))) le_rfl)) (by positivity)
    · intro i hi hni
      exact sum_nonneg fun j hj => cell_pos _ _ _ _ _ _ _ _
  · exact lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ha (nonneg_of_mul_nonneg_right hb.1 hc.fee))) ha'

structure ShiftBill19 where
  fee : LinearBill19
  tax : ℕ
  r : ℕ
  w : ℕ

namespace ShiftBill19
open OnePlan19
def net (G : ShiftBill19) (j g B U : ℕ) (z : ℚ) :=
  (G.fee.eval j g B U:ℚ) - G.tax*(z+1)

structure Datum (G : ShiftBill19) (V : Extent19) (p : nab6)
    (j g B U : ℕ) (z : ℚ) : Prop where
  pos : 0 < z
  cap : z ≤ p.left
  chord : Chord19 (naE2 p.v j g p.s) (nad6 p.v j g p.s B U) (nad6 p.v j g p.s G.r G.w)
    (nad6 p.v j g p.s 144503 63003+p.eps) ((720/p.f)*z)
    (144500/(G.r+V.b0)+1) V.b1 (nad6 p.v j g p.s B U) (G.net j g B U z) p.slope

variable {G : ShiftBill19} {R : LinearBill19} {V : Extent19} {p : nab6}
  {a b c d j g B U : ℕ} {x y z z₁ z₂ : ℚ}

theorem Datum.mix {A C D F : ℕ} (h : Datum G V p a b A C z₁) (h' : Datum G V p c d D F z₂)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=1)
    (ha : (j:ℚ) = x*a+y*c) (hb : (g:ℚ) = x*b+y*d)
    (hB : (B:ℚ) = x*A+y*D) (hU : (U:ℚ) = x*C+y*F)
    (he : z = x*z₁+y*z₂)
    (hM : nad6 p.v j g p.s B U = x*nad6 p.v a b p.s A C+y*nad6 p.v c d p.s D F) :
    Datum G V p j g B U z := by
  have aux (t : ℚ) : t=x*t+y*t := by rw [←add_mul,hs,one_mul]
  constructor
  · rw [he]
    rcases hx.eq_or_lt with hx|hx
    · subst x
      rw [zero_add] at hs
      simpa [hs] using h'.pos
    exact add_pos_of_pos_of_nonneg (mul_pos hx h.pos) (mul_nonneg hy h'.pos.le)
  · rw [he]
    exact (add_le_add (mul_le_mul_of_nonneg_left h.cap hx)
      (mul_le_mul_of_nonneg_left h'.cap hy)).trans_eq (aux _).symm
  refine h.chord.mix h'.chord hx hy hs ?_ hM ?_ ?_ ?_ hM ?_
  · unfold naE2
    dsimp only
    rw [ha,hb]
    ring
  · unfold nad6
    dsimp only
    rw [ha,hb]
    ring
  · unfold nad6
    dsimp only
    rw [ha,hb]
    linear_combination aux p.eps
  · rw [he]
    ring
  apply le_of_eq
  unfold net
  rw [he,G.fee.combine hs ha hb hB hU]
  linear_combination -(G.tax:ℚ)*hs

theorem Datum.axis (h : Datum G V p a b B U (R.eval a b B U))
    (h' : Datum G V p c d B U (R.eval c d B U))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=1)
    (ha : (j:ℚ) = x*a+y*c) (hb : (g:ℚ) = x*b+y*d) :
    Datum G V p j g B U (R.eval j g B U) := by
  have aux (z : ℚ) : z=x*z+y*z := by rw [←add_mul,hs,one_mul]
  refine h.mix h' hx hy hs ha hb (aux _) (aux _) (R.combine hs ha hb (aux _) (aux _)) ?_
  unfold nad6
  dsimp only
  rw [ha,hb]
  ring

theorem Datum.other (h : Datum G V p j g a b (R.eval j g a b))
    (h' : Datum G V p j g c d (R.eval j g c d))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=1)
    (ha : (B:ℚ) = x*a+y*c) (hb : (U:ℚ) = x*b+y*d) :
    Datum G V p j g B U (R.eval j g B U) := by
  have aux (z : ℚ) : z=x*z+y*z := by rw [←add_mul,hs,one_mul]
  refine h.mix h' hx hy hs (aux _) (aux _) ha hb (R.combine hs (aux _) (aux _) ha hb) ?_
  unfold nad6
  dsimp only
  rw [ha,hb]
  ring

theorem Datum.segment (h : Datum G V p j g B U z₁) (h' : Datum G V p j g B U z₂)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=1) (he : z=x*z₁+y*z₂) :
    Datum G V p j g B U z := by
  have aux (t : ℚ) : t=x*t+y*t := by rw [←add_mul,hs,one_mul]
  exact h.mix h' hx hy hs (aux _) (aux _) (aux _) (aux _) he (aux _)

def stamp (G : ShiftBill19) (V : Extent19) (p : nab6)
    (R : LinearBill19) (j g B U : ℕ) : Prop :=
  let n := R.eval j g B U
  let a := G.fee.eval j g B U - G.tax*(n+1)
  let k := netM18 p.v j g p.s B U
  let z := netM18 p.v j g p.s 144503 63003 + p.eps
  let h := netH18 p.v j g p.s
  0 < n ∧ n ≤ p.left ∧ 0 ≤ a ∧
    naY8 h k (netM18 p.v j g p.s G.r G.w) z (720*n.toNat) p.f (144500/(G.r+V.b0)+1) a.toNat p.slope

variable {G : ShiftBill19} {p : nab6} {R : LinearBill19} {E V : Extent19}
  {j g B U : ℕ} {wide : Bool} {Q : Reach19}

instance : Decidable (G.stamp V p R j g B U) := by unfold stamp;dsimp only;infer_instance

theorem of_nat {z : ℤ} (hz : 0 ≤ z) : (z.toNat:ℚ) = (z:ℚ) := by
  rw [←Int.cast_natCast,Int.toNat_of_nonneg hz]

theorem stamp.sound (h : G.stamp V p R j g B U) (hs : 33*p.v ≤ p.s) :
    G.Datum V p j g B U (R.eval j g B U) := by
  obtain ⟨hl,hr,ht,hc⟩ := h
  have hi := hc.sound V.b1
  rw [of_nat ht,Nat.cast_mul,of_nat hl.le,Nat.cast_ofNat,
      Nat.cast_add,naX1 hs,nag6 hs,nag6 hs,nag6 hs] at hi
  refine ⟨Int.cast_pos.mpr hl,by exact_mod_cast hr,?_⟩
  unfold net
  rw [div_mul_eq_mul_div]
  push_cast at hi
  exact hi

def faces (G : ShiftBill19) (E V : Extent19) (p : nab6) (R : LinearBill19) : Prop :=
  OnePlan19.vertices E (fun j g => OnePlan19.vertices V (fun B U => G.stamp V p R j g B U))

instance : Decidable (G.faces E V p R) := by unfold faces;infer_instance

theorem faces.sound (h : G.faces E V p R) (he : E.has j g) (hv : V.has B U)
    (hs : 33*p.v ≤ p.s) : G.Datum V p j g B U (R.eval j g B U) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have aux {a b : ℕ} (hh : vertices V (fun B U => G.stamp V p R a b B U)) :
      G.Datum V p a b B U (R.eval a b B U) := by
    obtain ⟨p₀,p₁,p₂,p₃⟩ := hh
    have hd : vertices V (fun B U => G.Datum V p a b B U (R.eval a b B U)) :=
      ⟨p₀.sound hs,p₁.sound hs,p₂.sound hs,p₃.sound hs⟩
    exact hd.all (fun ha hb => Datum.other ha hb) hv
  have hd : vertices E (fun j g => G.Datum V p j g B U (R.eval j g B U)) :=
    ⟨aux h₁,aux h₂,aux h₃,aux h₄⟩
  exact hd.all (fun ha hb => Datum.axis ha hb) he

end ShiftBill19

end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace ShiftBill19
variable{G:ShiftBill19}{V E:Extent19}{j g B U r w:ℕ}
 {R S:LinearBill19}{p:nab6}{m:ℚ}{see wide:Bool}
def dual(G:ShiftBill19)(E V:Extent19)(p:nab6)(R S:LinearBill19):Prop:=
 let k:=netM18 p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=netM18 p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.eps ∧
  p.rate*y*a*min (6*(720*(p.left+1))+3*k*p.f) (12*(720*(p.left+1))+k*p.f)
   ≤ p.eps^2*p.f*(q*6*p.f)∧G.faces E V p R∧G.faces E V p S
instance:Decidable (G.dual E V p R S):=by unfold dual;dsimp only;infer_instance
theorem dual.sound(h:G.dual E V p R S)(he:E.has j g)(hv':V.has B U)
  (hmin:0<V.b0)(hb₀:G.r≤r)(hu₀:G.w≤w)
  (hlo:(R.eval j g B U:ℚ)≤ m)(hhi:m≤(S.eval j g B U:ℚ))
  (hT:naL4 j g p.s p.v p.f p.rate wide see):
  ∃μ,μ+G.tax*m≤G.fee.eval j g B U∧nav1 wide see j g B U r w m μ:=by
 let n:= ⌊m⌋₊
 let l:=R.eval j g B U
 let u:=S.eval j g B U
 have hn':m<(n:ℚ)+1:=Nat.lt_floor_add_one m
 have hd₁:=(h.2.2.2.2.2.2.1).sound he hv' h.2.1
 have hd₂:=(h.2.2.2.2.2.2.2).sound he hv' h.2.1
 have hnm:(n:ℚ)≤ m:=Nat.floor_le (hd₁.pos.le.trans hlo)
 have hlpos:0≤l:=by exact_mod_cast hd₁.pos.le
 have hupos:0≤u:=by exact_mod_cast hd₂.pos.le
 have hh₁:(l.toNat:ℚ)≤ m:=(of_nat hlpos).le.trans hlo
 have hh₂:(n:ℚ)≤(u.toNat:ℚ):=hnm.trans (hhi.trans_eq (of_nat hupos).symm)
 obtain⟨x,y,hx,hy,hadd,hnc⟩:=na0H (Nat.le_floor hh₁) (Nat.cast_le.mp hh₂)
 rw[of_nat hlpos,of_nat hupos] at hnc
 obtain⟨hn,ht,h₀⟩:=hd₁.segment hd₂ hx hy hadd hnc
 have hl:=Nat.cast_pos (α:=ℚ) |>.mp hn
 have hu:=Nat.cast_le (α:=ℚ) |>.mp ht
 refine⟨G.net j g B U n,?_,n,p.s,p.v,p.f,p.rate,p.eps,hnm,hT,?_⟩
 · unfold net
   linarith only[mul_le_mul_of_nonneg_left hn'.le (Nat.cast_nonneg G.tax)]
 intro box l hg
 obtain⟨hv,hs,hf,hr,her,hm,_⟩:=h
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/(r+B)≤144500/(G.r+V.b0):=
  Nat.div_le_div_left (Nat.add_le_add hb₀ hb) (by omega)
 have hc:=h₀.forward (nad6.grow hs le_rfl le_rfl hb₀ hu₀) le_rfl
  (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ha:0≤(a:ℚ)/q:=by positivity
 refine⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · refine⟨Nat.cast_pos.mpr her,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (horizontalI hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact verticalI hq h₂
   rw[hg.mixed_eq,hg.mixed_eq,←nag6 hs,←nag6 hs]
   apply na2G hf hq
   have hg₁:=netM18.grow hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=netM18.grow hs he.2.1 he.2.2.2 hb' hw'
   refine le_trans ?_ hm
   change p.rate*netM18 p.v j g p.s 144503 63003*a*_≤_
   gcongr
 rw[hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq]
 intro J
 exact hc.valid
end ShiftBill19
theorem nav1.raise{j g B U r w:ℕ}{m m' μ:ℚ}{see wide:Bool}
  (h:nav1 wide see j g B U r w m μ)(hm:m≤ m'):
  nav1 wide see j g B U r w m' μ:=by
 obtain⟨n,s,v,f,R,ε,hn,hh,hp⟩:=h
 exact⟨n,s,v,f,R,ε,hn.trans hm,hh,hp⟩
theorem nav1.simple{j g B U r w:ℕ}{m μ:ℚ}{wide:Bool}
  (h:nav1 wide false j g B U r w m μ):
  nag3 wide j g B U r w m μ:=by
 obtain⟨n,s,v,f,R,ε,hn,hh,hp⟩:=h
 exact⟨n,s,v,f,R,ε,hn,hh.resolve_right (by simp),hp⟩
end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
variable{N m:ℕ}{h k c z d p q κ σ t:ℚ}
 {z₁ d₁ σ₁ z₂ d₂ σ₂:ℚ}
variable{t₁ t₂:ℚ}
theorem Chord19.between(h₀:Chord19 h k c z₁ d₁ N m κ σ₁ t₁)
  (h₃:Chord19 h k c z₂ d₂ N m κ σ₂ t₂)
  (hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (ez:z=p*z₁+q*z₂)(ed:d=p*d₁+q*d₂)(eσ:p*σ₁+q*σ₂≤σ)
  (hd':d₁≤d₂)(ht':t₂≤t₁):
  Chord19 h k c z d N m κ σ (p*t₁+q*t₂):=by
 have aux (x:ℚ):x=p*x+q*x:=by rw[←add_mul,hs,one_mul]
 have prod:p*(d₁*t₁)+q*(d₂*t₂)≤d*(p*t₁+q*t₂):=by
  rw[ed]
  have ha:=mul_nonneg (mul_nonneg hp hq) (mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr ht'))
  linear_combination ha-(p*d₁*t₁+q*d₂*t₂)*hs
 have pos (x y:ℚ) (hx:0<x) (hy:0<y):0<p*x+q*y:=by
  rcases hp.eq_or_lt with hp'|hp'
  · subst p
    rw[zero_add] at hs
    rw[hs,zero_mul,one_mul,zero_add]
    exact hy
  exact add_pos_of_pos_of_nonneg (mul_pos hp' hx) (mul_nonneg hq hy.le)
 have hh:=h₀.pos
 have hd:=ed.symm ▸ pos _ _ h₀.fee h₃.fee
 obtain⟨a,ha,ha'⟩:=h₀.bound
 obtain⟨b,hb,hb'⟩:=h₃.bound
 refine⟨hh,hd,p*a+q*b,⟨?_,?_⟩,?_⟩
 · exact le_trans (add_nonneg (mul_nonneg hp ha.1) (mul_nonneg hq hb.1)) prod
 · intro e he hm
   have hc:bill h k c z d N e ≤
     p*bill h k c z₁ d₁ N e+q*bill h k c z₂ d₂ N e:=by
    unfold bill row cell
    rw[mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _=> ?_
    rw[mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _=>scaled_chord hp hq hh h₀.pos h₃.pos (aux _) ?_
    rw[ez,ed]
    linear_combination-(i:ℚ)*aux k-((i+j+1:ℕ):ℚ)*aux c
   have hge:(1:ℚ)≤e:=by exact_mod_cast he
   have hh':=mul_le_mul_of_nonneg_left prod (mul_nonneg (sub_nonneg.mpr hge) (Nat.cast_nonneg e))
   exact hc.trans ((add_le_add (mul_le_mul_of_nonneg_left (ha.2 e he hm) hp)
    (mul_le_mul_of_nonneg_left (hb.2 e he hm) hq)).trans (by linarith only[hh']))
 · have h₁':=sub_pos.mpr ha'
   have h₂':=sub_pos.mpr hb'
   linarith only[pos _ _ h₁' h₂',eσ]
end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace ShiftBill19
variable{R M N f q a k A C P B G n D X₀ Y₀:ℕ}
def line(B G:ℕ)(t:ℚ):ℚ:=(B:ℚ)+G*(t/naa8)
def tangent(P B G X₀ Y₀ D:ℕ):Prop:=
 2*P*D*B≥P^2*D+Y₀∧2*P*D*G≥X₀
instance:Decidable (tangent P B G X₀ Y₀ D):=by unfold tangent;infer_instance
theorem tangent.sound(h:tangent P B G X₀ Y₀ D)(t:ℚ)(ht:0≤t):
  X₀*(t/naa8)+Y₀≤(line B G t)^2*D:=by
 have h₁:(P:ℚ)^2*D+Y₀≤2*P*D*B:=by exact_mod_cast h.1
 have h₂:(X₀:ℚ)≤2*P*D*G:=by exact_mod_cast h.2
 have h₃:=mul_le_mul_of_nonneg_right h₂ (show 0≤t/naa8 from
  div_nonneg ht (Nat.cast_nonneg _))
 have h₄:=mul_nonneg (sq_nonneg (line B G t-P)) (Nat.cast_nonneg (α:=ℚ) D)
 unfold line at *
 linarith only[h₁,h₃,h₄]
def assures(P B G A k f q:ℕ):Prop:=
 tangent P B G (A*(6*720*naa8)) (A*(6*720+3*k*f)) (f*(q*6*f)) ∨
 tangent P B G (A*(12*720*naa8)) (A*(12*720+k*f)) (f*(q*6*f))
instance:Decidable (assures P B G A k f q):=by unfold assures;infer_instance
theorem assures.sound(h:assures P B G A k f q)(n:ℕ):
  (A:ℚ)*min (6*(720*((n:ℚ)+1))+3*k*f) (12*(720*((n:ℚ)+1))+k*f) ≤
   (line B G n)^2*f*(q*6*f):=by
 have w:(naa8:ℚ)*(n/naa8:ℚ)=n:=
  mul_div_cancel₀ _ (show(naa8:ℚ)≠0 by norm_num[naa8])
 rcases h with h|h
 · apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg A))
   have aux:=h.sound n (Nat.cast_nonneg _)
   simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at aux
   linear_combination aux-(A:ℚ)*6*720*w
 · apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg A))
   have aux:=h.sound n (Nat.cast_nonneg _)
   simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at aux
   linear_combination aux-(A:ℚ)*12*720*w
theorem nbh9(hf:0<f)(hq:0<q)
  (hh:(R:ℚ)*M*a*min (6*(720*((n:ℚ)+1))+3*k*f) (12*(720*((n:ℚ)+1))+k*f) ≤
   (line B G n)^2*f*(q*6*f)):
  (R:ℚ)*(M:ℚ)*(a/q)*min (density f (n+1)+k/2) (2*density f (n+1)+k/6) ≤
   (line B G n)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*((n:ℚ)+1))+3*k*f) (12*(720*((n:ℚ)+1))+k*f) with ha|ha
 · rw[min_eq_left ha] at hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[density_eq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
   field_simp
   linarith only[hh]
 rw[min_eq_right ha] at hh
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
 rw[density_eq,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
 field_simp
 linarith only[hh]
end ShiftBill19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
structure Glide19 where
 s:ℕ
 v:ℕ
 f:ℕ
 rate:ℕ
 slope:ℕ
 last:ℕ
 pivot:ℕ
 base:ℕ
 grad:ℕ
namespace ShiftBill19
open OnePlan19
structure Node(G:ShiftBill19) (V:Extent19) (p:Glide19) (l:ℕ)
  (j g B U:ℕ)(z:ℚ):Prop where
 pos:0<z
 chord:Chord19 (naE2 p.v j g p.s) (nad6 p.v j g p.s B U) (nad6 p.v j g p.s G.r G.w)
  (nad6 p.v j g p.s 144503 63003+line p.base p.grad z) ((720/p.f)*z)
  (144500/(G.r+V.b0)+1) V.b1 (nad6 p.v j g p.s B U) (G.net j g B U z) l
variable{G:ShiftBill19}{R:LinearBill19}{V:Extent19}{p:Glide19}{l:ℕ}
 {a b c d j g B U:ℕ}{x y z z₁ z₂:ℚ}
theorem Node.mix{A C D F:ℕ}(h:Node G V p l a b A C z₁)(h':Node G V p l c d D F z₂)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d)
  (hB:(B:ℚ)=x*A+y*D)(hU:(U:ℚ)=x*C+y*F)
  (he:z=x*z₁+y*z₂)
  (hM:nad6 p.v j g p.s B U=x*nad6 p.v a b p.s A C+y*nad6 p.v c d p.s D F):
  Node G V p l j g B U z:=by
 have aux (t:ℚ):t=x*t+y*t:=by rw[←add_mul,hs,one_mul]
 constructor
 · rw[he]
   rcases hx.eq_or_lt with hx|hx
   · subst x
     rw[zero_add] at hs
     simpa[hs] using h'.pos
   exact add_pos_of_pos_of_nonneg (mul_pos hx h.pos) (mul_nonneg hy h'.pos.le)
 refine h.chord.mix h'.chord hx hy hs ?_ hM ?_ ?_ ?_ hM ?_
 · unfold naE2
   dsimp only
   rw[ha,hb]
   ring
 · unfold nad6
   dsimp only
   rw[ha,hb]
   ring
 · unfold nad6
   dsimp only
   rw[ha,hb]
   unfold line
   rw[he]
   linear_combination aux p.base
 · rw[he]
   ring
 apply le_of_eq
 unfold net
 rw[he,G.fee.combine hs ha hb hB hU]
 linear_combination -(G.tax:ℚ)*hs
theorem Node.axis(h:Node G V p l a b B U (R.eval a b B U))
  (h':Node G V p l c d B U (R.eval c d B U))
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d):
  Node G V p l j g B U (R.eval j g B U):=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs ha hb (aux _) (aux _) (R.combine hs ha hb (aux _) (aux _)) ?_
 unfold nad6
 dsimp only
 rw[ha,hb]
 ring
theorem Node.other(h:Node G V p l j g a b (R.eval j g a b))
  (h':Node G V p l j g c d (R.eval j g c d))
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(B:ℚ)=x*a+y*c)(hb:(U:ℚ)=x*b+y*d):
  Node G V p l j g B U (R.eval j g B U):=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs (aux _) (aux _) ha hb (R.combine hs (aux _) (aux _) ha hb) ?_
 unfold nad6
 dsimp only
 rw[ha,hb]
 ring
def imprint(G:ShiftBill19)(V:Extent19)(p:Glide19)(l:ℕ)
  (R:LinearBill19)(j g B U:ℕ):Prop:=
 let n:=R.eval j g B U
 let a:=G.fee.eval j g B U-G.tax*(n+1)
 let k:=netM18 p.v j g p.s B U
 let z:=netM18 p.v j g p.s 144503 63003+(p.base+p.grad*(n.toNat/naa8))
 let h:=netH18 p.v j g p.s
 0<n∧n.toNat/naa8*naa8=n.toNat∧0≤a ∧
  naY8 h k (netM18 p.v j g p.s G.r G.w) z (720*n.toNat) p.f (144500/(G.r+V.b0)+1) a.toNat l
variable{G:ShiftBill19}{p:Glide19}{l:ℕ}{R:LinearBill19}{E V:Extent19}
 {j g B U:ℕ}{wide:Bool}{Q:Reach19}
instance:Decidable (G.imprint V p l R j g B U):=by unfold imprint;dsimp only;infer_instance
theorem imprint.sound(h:G.imprint V p l R j g B U)(hs:33*p.v≤p.s):
  G.Node V p l j g B U (R.eval j g B U):=by
 obtain⟨hl,hr,ht,hc⟩:=h
 have hi:=hc.sound V.b1
 rw[of_nat ht,Nat.cast_mul,of_nat hl.le,Nat.cast_ofNat,
   Nat.cast_add,naX1 hs,nag6 hs,nag6 hs,nag6 hs] at hi
 have eq:(((R.eval j g B U).toNat/naa8:ℕ):ℚ)=((R.eval j g B U):ℚ)/naa8:=by
  rw[eq_div_iff (show(naa8:ℚ)≠0 by norm_num[naa8]),←Nat.cast_mul,hr,of_nat hl.le]
 refine⟨Int.cast_pos.mpr hl,?_⟩
 unfold net
 rw[div_mul_eq_mul_div]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,eq,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_add,Int.cast_one] at hi
 exact hi
def corners(G:ShiftBill19)(E V:Extent19)(p:Glide19)(l:ℕ)(R:LinearBill19):Prop:=
 OnePlan19.vertices E (fun j g=>OnePlan19.vertices V (fun B U=>G.imprint V p l R j g B U))
instance:Decidable (G.corners E V p l R):=by unfold corners;infer_instance
theorem corners.sound(h:G.corners E V p l R)(he:E.has j g)(hv:V.has B U)
  (hs:33*p.v≤p.s):G.Node V p l j g B U (R.eval j g B U):=by
 obtain⟨h₁,h₂,h₃,h₄⟩:=h
 have aux {a b:ℕ} (hh:vertices V (fun B U=>G.imprint V p l R a b B U)):
   G.Node V p l a b B U (R.eval a b B U):=by
  obtain⟨p₀,p₁,p₂,p₃⟩:=hh
  have hd:vertices V (fun B U=>G.Node V p l a b B U (R.eval a b B U)):=
   ⟨p₀.sound hs,p₁.sound hs,p₂.sound hs,p₃.sound hs⟩
  exact hd.all (fun ha hb=>Node.other ha hb) hv
 have hd:vertices E (fun j g=>G.Node V p l j g B U (R.eval j g B U)):=
  ⟨aux h₁,aux h₂,aux h₃,aux h₄⟩
 exact hd.all (fun ha hb=>Node.axis ha hb) he
end ShiftBill19
end Aster71.Layers
end
end
section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
namespace ShiftBill19
variable{G:ShiftBill19}{V E:Extent19}{j g B U r w:ℕ}
 {R S:LinearBill19}{p:Glide19}{m:ℚ}{see wide:Bool}
def glide(G:ShiftBill19)(E V:Extent19)(p:Glide19)(R S:LinearBill19):Prop:=
 let k:=netM18 p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=netM18 p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.base ∧
  assures p.pivot p.base p.grad (p.rate*y*a) k p.f q∧p.last≤p.slope ∧
  G.corners E V p p.slope R∧G.corners E V p p.last S
instance:Decidable (G.glide E V p R S):=by unfold glide;dsimp only;infer_instance
theorem glide.sound(h:G.glide E V p R S)(he:E.has j g)(hv':V.has B U)
  (hmin:0<V.b0)(hb₀:G.r≤r)(hu₀:G.w≤w)
  (hlo:(R.eval j g B U:ℚ)≤ m)(hhi:m≤(S.eval j g B U:ℚ))
  (hT:naL4 j g p.s p.v p.f p.rate wide see):
  ∃μ,μ+G.tax*m≤G.fee.eval j g B U∧nav1 wide see j g B U r w m μ:=by
 let n:= ⌊m⌋₊
 let l:=R.eval j g B U
 let u:=S.eval j g B U
 have hn':m<(n:ℚ)+1:=Nat.lt_floor_add_one m
 have hd₁:=(h.2.2.2.2.2.2.2.1).sound he hv' h.2.1
 have hd₂:=(h.2.2.2.2.2.2.2.2).sound he hv' h.2.1
 have hnm:(n:ℚ)≤ m:=Nat.floor_le (hd₁.pos.le.trans hlo)
 have hlpos:0≤l:=by exact_mod_cast hd₁.pos.le
 have hupos:0≤u:=by exact_mod_cast hd₂.pos.le
 have hh₁:(l.toNat:ℚ)≤ m:=(of_nat hlpos).le.trans hlo
 have hh₂:(n:ℚ)≤(u.toNat:ℚ):=hnm.trans (hhi.trans_eq (of_nat hupos).symm)
 obtain⟨x,y,hx,hy,hadd,hnc⟩:=na0H (Nat.le_floor hh₁) (Nat.cast_le.mp hh₂)
 rw[of_nat hlpos,of_nat hupos] at hnc
 have h₀:Chord19 (naE2 p.v j g p.s) (nad6 p.v j g p.s B U)
   (nad6 p.v j g p.s G.r G.w)
   (nad6 p.v j g p.s 144503 63003+line p.base p.grad n) ((720/p.f)*n)
   (144500/(G.r+V.b0)+1) V.b1 (nad6 p.v j g p.s B U) (G.net j g B U n)
   (x*p.slope+y*p.last):=by
  refine hd₁.chord.between hd₂.chord hx hy hadd ?_ ?_ ?_ ?_ (Nat.cast_le.mpr h.2.2.2.2.2.2.1)
  · unfold line
    rw[hnc]
    dsimp only[l,u]
    linear_combination -(nad6 p.v j g p.s 144503 63003+p.base)*hadd
  · rw[hnc]
    dsimp only[l,u]
    ring
  · unfold net
    rw[hnc]
    dsimp only[l,u]
    linear_combination ((G.fee.eval j g B U:ℚ)-G.tax)*hadd
  exact mul_le_mul_of_nonneg_left (hlo.trans hhi) (by positivity)
 have hl:=Nat.cast_pos (α:=ℚ) |>.mp (show(0:ℚ)<n from hd₁.pos.trans_le
  (by rw[←of_nat hlpos];exact Nat.cast_le.mpr (Nat.le_floor hh₁)))
 refine⟨G.net j g B U n,?_,n,p.s,p.v,p.f,p.rate,line p.base p.grad n,hnm,hT,?_⟩
 · unfold net
   linarith only[mul_le_mul_of_nonneg_left hn'.le (Nat.cast_nonneg G.tax)]
 intro box l hg
 obtain⟨hv,hs,hf,hr,her,hm,_⟩:=h
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/(r+B)≤144500/(G.r+V.b0):=
  Nat.div_le_div_left (Nat.add_le_add hb₀ hb) (by omega)
 have hc:=h₀.forward (nad6.grow hs le_rfl le_rfl hb₀ hu₀) le_rfl
  (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ha:0≤(a:ℚ)/q:=by positivity
 refine⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · have heps:(0:ℚ)<line p.base p.grad n:=by unfold line;positivity
   refine⟨heps,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (horizontalI hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact verticalI hq h₂
   rw[hg.mixed_eq,hg.mixed_eq,←nag6 hs,←nag6 hs]
   apply nbh9 hf hq
   have hg₁:=netM18.grow hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=netM18.grow hs he.2.1 he.2.2.2 hb' hw'
   have hv₁:=hm.sound n
   rw[Nat.cast_mul,Nat.cast_mul] at hv₁
   refine le_trans ?_ hv₁
   gcongr
 rw[hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq]
 intro J
 exact hc.valid
end ShiftBill19
end Aster71.Layers
end
end
end
