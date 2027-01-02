import ProximityPrize.SubmissionLower.CouponPayAll20
import ProximityPrize.SubmissionLower.KioskChecked20
import ProximityPrize.SubmissionLower.KioskEntry20
import ProximityPrize.SubmissionLower.PilotCash20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 35000000
set_option maxRecDepth 60000
set_option synthInstance.maxHeartbeats 180000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip ahk.Dual a9c
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}{P:Ideal R}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{ls:List Bin}{p:f8P}{xx:ℕ→ℕ}
variable{a b:Certificate.Interval.gio E}{v:Family}{r:Entry}
open ahk.Geo.Flow ahk.Geo.baE
namespace kRq
structure Room(v i y:ℚ):Prop where
 one:1≤v
 front:0≤ i
 au4:7*v≤y
 agx:i≤28/25*(y-7*v)
variable{v u k i y n x b:ℚ}
theorem Room.prod(q:Room v i y):v*i≤1/25*y^2:=by
 have hv:0≤v:=by linarith only[q.one]
 linarith only[mul_le_mul_of_nonneg_left q.agx hv,sq_nonneg (y-14*v)]
theorem Room.agl(q:Room v i y)(hx:y≤x)
  (h:n*aae.scale≤40*v*aae.p*(k*i+b*v)+3500000000000)
  (h₁:40*(k*i+b*v)≤(250+14*x)*i):
  n≤val 157*(x+38)^2*y:=by
 have hv:0≤v:=by linarith only[q.one]
 have hlow:7≤y:=by linarith only[q.one,q.au4]
 have hy:0≤y:=by linarith only[hlow]
 have ht:250+14*x≤14*(x+38):=by linarith
 have hp:=mul_le_mul_of_nonneg_left h₁ hv
 have h₂:=mul_le_mul ht q.prod (mul_nonneg hv q.front) (by linarith only[hx,hy])
 have h₃:y^2≤(x+38)*y:=by
  linarith only[mul_le_mul_of_nonneg_right hx hy,hy]
 have h₄:=mul_le_mul_of_nonneg_left h₃ (by linarith only[hx,hy]:0≤x+38)
 have h₅:14175≤(x+38)^2*y:=by
  have hh:(45:ℚ)≤x+38:=by linarith only[hlow,hx]
  have he:(45:ℚ)^2≤(x+38)^2:=sq_le_sq' (by linarith only[hh]) hh
  exact(show(14175:ℚ)≤45^2*7 by norm_num).trans
   (mul_le_mul he hlow (by norm_num) (sq_nonneg _))
 norm_num[Dual.val,Certificate.rat,Dual.unit,aae.p,aae.scale] at h ⊢
 linarith only[h,hp,h₂,h₄,h₅]
theorem Room.medium(q:Room v i y)(hb:b≤183/100*i)
  (h:n*aae.scale≤40*v*aae.p*(2/θ*i+b*v)+3500000000000)(hx:y≤x):
  n≤val 157*(x+38)^2*y:=by
 apply q.agl hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right (q.au4.trans hx) q.front,
  mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
theorem Room.aaS(q:Room v i y)(hb:b≤183/100*i)
  (h:n*aae.scale≤40*v*aae.p*((v+1)/θ*i+b*v)+3500000000000)
  (hx:y≤x)(hl:14*v≤x):
  n≤val 157*(x+38)^2*y:=by
 apply q.agl hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right hl q.front,
  mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
theorem Room.qrA(q:Room v i y)(hn:n≤265)(hv:48≤v)
  (hx:14*v≤x):n≤val 157*(x+38)^2*y:=by
 have hh:336≤y:=by linarith only[hv,q.au4]
 have ht:(710:ℚ)^2≤(x+38)^2:=sq_le_sq' (by linarith only[hx,hv]) (by linarith only[hx,hv])
 exact hn.trans ((show(265:ℚ)≤val 157*710^2*336 by norm_num[Dual.val,Certificate.rat,Dual.unit]).trans
  (mul_le_mul (mul_le_mul_of_nonneg_left ht (gcn _)) hh (by norm_num)
   (mul_nonneg (gcn _) (sq_nonneg _))))
end kRq
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.avX}{cv:κ→ Curve}
structure hC8(P:Ideal R) (F:R):Prop where
 one:1≤a7k P
 width:a7k P≤110
 front:0≤hDJ P
 reverse:0≤ggq P
 maxI:hDJ P≤850
 hDN:ggq P≤9800
 hDT:(bbf F:ℚ)≤18000
 aE3:(bbf F:ℚ)*a7k P≤1100000
 hDW:(bbg F:ℚ)≤183/100*hDJ P
variable{k w u v:ℚ}{L:List (Ideal R)}
theorem hC8.jets(b:hC8 P F)(hp:Parent P true):
  hDY P≤60000000:=by
 have h₀:=hDI hp
 have hl:0≤hDJ P+ggq P+2*(hDi.A+hDi.B)*a7k P:=
  add_nonneg (add_nonneg b.front b.reverse) (mul_nonneg
   (by norm_num[hDi.A,hDi.B]) h₀)
 have hu:hDJ P+ggq P+2*(hDi.A+hDi.B)*a7k P≤10650+89*a7k P:=by
  rw[hDi.A,hDi.B];linarith only[b.maxI,b.hDN,h₀,b.width]
 have hh:=(hDm hp h₀).trans (sq_le_sq' (by linarith only[hl,hu]) hu)
 apply le_of_mul_le_mul_right _ (show 0<2*a7k P by linarith only[b.one])
 linarith only[hh,mul_le_mul_of_nonneg_right b.width h₀,b.one]
/-- The smaller near-section rectangle gives a single bound on both classes of cuts. -/
theorem hDh.hDL(h:hDh L P F k)(b:hC8 P F)
  (hp:Parent P true)(hk:k≤186):hC9 L:=by
 have hs:(bbg F:ℚ)≤1556:=by linarith only[b.hDW,b.maxI]
 constructor
 · exact h.count.trans ((mul_le_mul hk b.width (hDI hp) (by norm_num)).trans (by norm_num))
 · linarith only[h.reverse,mul_le_mul hk b.hDN b.reverse (by norm_num),b.aE3]
 linarith only[h.jets,mul_le_mul hk (b.jets hp)
  (show 0≤hDY P from div_nonneg
   (gdM ((hDS hDM hDM).cons hDM) hp.size.le) (by norm_num)) (by norm_num),
  mul_le_mul b.hDT b.maxI b.front (by norm_num),mul_le_mul hs b.hDN b.reverse (by norm_num)]
theorem hDy(hp:Parent P true)(pk:gc8 g s t h)(tc:gdb c h)
  (pr:c.L≤72936)(sub:Γ⊆t)(onP:On g s P Γ)
  (p:baC P F d)(hy:1≤bbi F)(hn:ggn P F)
  (b:hC8 P F)(hr:hDe P F w)(r:hDc w u)
  (hx:θ*(bbh F:ℚ)≤v)(hy':(bbi F:ℚ)+1≤v)(hv:v/θ≤186):
  (Γ.card:ℚ)≤u*aae.p*(v/θ*hDJ P+bbg F*a7k P)+3500000000000:=by
 obtain⟨Q,N,D₀,a,hn⟩:=hn hy
 obtain⟨L,hL⟩:=gds hp.prime hn (show dim P=2+1 from hp.size)
 have hs:=hDG hp a hL hx hy'
 have he:=hs.hDL b hp hv
 apply le_trans _ (he.total hs (by linarith only[r.hDX]))
 have hl:=ggx hL hp.prime hp.size hn onP
  (fun x hx'=>a.eval p.free g s x (onP x hx' _ p.mem)) (x:=1) zero_le_one
  (agx:=hDk u)
 rw[one_mul] at hl
 apply hl
 intro J hJ Δ hΔ hz
 obtain⟨hj,hj₁,hj₂,hj₃⟩:=hL.has J hJ
 obtain⟨ht,hk⟩:=he.d4m (fun M hM=>(hL.has M hM).2.2.2) hJ
 rw[one_mul]
 exact hDn pk tc pr sub hr r a hn hj hj₃ hj₁ hj₂ ht hk Δ hΔ hz
end ahk.Geo
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip ahk.Dual a9c
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}{P:Ideal R}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{ls:List Bin}{p:f8P}{xx:ℕ→ℕ}
variable{a b:Certificate.Interval.gio E}{v:Family}{r:Entry}
open ahk.Geo.Flow ahk.Geo.baE aAy.fE4
namespace kRq
variable{F:R}{d:ℕ}
theorem bound(m:aAy.fE4.aKn P r)(hv:dim (ggH P)=3)
  (p:baC P F d)(hy:1≤bbi F)
  (last:r.H≤750∧r.J≤750):
  hC8 P F∧Room (a7k P) (hDJ P) r.H∧14*a7k P≤r.G:=by
 have ha:=oAB p.pos (p.h5y m.parent.prime m.parent.size hv)
 have hb:=oAB p.pos (p.aRU m.parent.prime m.parent.size hv)
 have hi:0≤hDJ P:=by linarith only[hb,Nat.cast_nonneg (α:=ℚ) (bbg F)]
 have hj:0≤ggq P:=by linarith only[ha,Nat.cast_nonneg (α:=ℚ) (bbf F)]
 have hg:=p.one_le m.parent.size hy
 have h₀:0≤a7k P:=by linarith only[hg]
 have hf:=m.front
 have hr:=m.back
 have hd:=m.jet
 have hm:hDJ P≤28/25*(r.H-7*a7k P) ∧
   ggq P≤13*(r.J-7*a7k P)∧14*a7k P≤r.G:=by
  unfold kRw at hf hr hd
  rcases qrB with ⟨he,h⟩|⟨he,h⟩|⟨he,h⟩ <;>
   rw[h] at hf hr hd<;>rw[he] at hf <;>
   norm_num only[Nat.cast_ofNat] at hf hr hd <;>
   refine⟨?_,?_,?_⟩<;>linarith only[hf,hr,hd,h₀,hi,hj]
 obtain⟨hI,hJ,hG⟩:=hm
 have hp:7*a7k P≤r.H:=by linarith only[hI,hi]
 refine⟨⟨hg,?_,hi,hj,?_,?_,?_,?_,hb⟩,⟨hg,hi,hp,hI⟩,hG⟩
 · linarith only[hp,last.1]
 · linarith only[hI,h₀,last.1]
 · linarith only[hJ,h₀,last.2]
 · linarith only[ha,hJ,h₀,last.2]
 have hu:ggq P≤13*(750-7*a7k P):=by linarith only[hJ,last.2]
 linarith only[mul_le_mul_of_nonneg_right ha h₀,mul_le_mul_of_nonneg_right hu h₀,
  sq_nonneg (750-14*a7k P)]
theorem front(p:baC P F d)(hy:1≤bbi F)
  (hx:4≤bbh F)(hb:19≤bbg F):kRa .front P:=by
 have hd:hXb.deep F:=⟨hy,Or.inl ⟨hx,by omega⟩⟩
 refine⟨F,d,p,?_⟩
 change hXd≤hEb.lens.h4x F
 rw[hXb.kRd]
 exact le_trans (by norm_num[hXd]) (hXb.dFI.avN p hd)
end kRq
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip ahk.Dual a9c
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}{P:Ideal R}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{ls:List Bin}{p:f8P}{xx:ℕ→ℕ}
variable{a b:Certificate.Interval.gio E}{v:Family}{r:Entry}
open aAy.hEF
namespace kRq
variable{e:Entry}{ak5:f8P}{sc:aAy.gil.Score}
theorem fixed(h:f8O ak5 e)
  (h₀:val (ak5.ag9.tick 0)≤e.t)(hn:e.t≤val (ak5.ag9.tick ak5.ag9.n))
  (hp:0<ak5.ag9.law.tax.C){s:Script}(f:gaR ak5.ag9.law e s.kind)
  (fit:fits ak5.ag9 sc s=true):aAy.gil.gij sc e 0:=by
 refine biG (s:=s) h₀ hn ?_ fit
 intro x u
 let w:=(ak5.ag9.aEe x).range
 have hw:(ak5.ag9.aEe x).gaT e:=by
  obtain⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩:=h.rows _ u.2.1 u.2.2.2
  exact⟨u.2.2.1,u.2.2.2,a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩
 refine⟨⟨h.count,h.af6,u.2.2.2,h.pay,h.control,h.degree,h.height,h.other,h.abu⟩,?_⟩
 refine⟨h.plain.local (w:=ak5.ag9.aEe x) hp h.count h.aDc u.2.2.1 (fun _=>val_zero.le),?_,?_,?_⟩
 · intro hk
   exact gbu h.height ((f.1 hk _ hw.front).trans
    (mul_le_mul_of_nonneg_right (ak5.ag9.law.phase.gb7 w) h.height))
 · intro hk
   exact gbu h.other (f.2.1 hk)
 intro h₁ h₂
 obtain⟨hf,he⟩:=f.2.2 h₁ h₂
 have hg:=hw.G.trans (val_le.mpr (le_max_left w.G w.H))
 have hfront:e.sH≤val w.H:=by
  apply hw.H.trans
  apply val_le.mpr
  change _≤(ak5.ag9.aEe x).J
  split
  · exact le_rfl
  exact le_max_left _ _
 have hh:=hfront.trans (val_le.mpr (le_max_right w.G w.H))
 have hsmall:=(he _ hg hh).trans
  (mul_le_mul_of_nonneg_right (ak5.ag9.law.phase.gbd w) h.height)
 refine⟨gbu h.height hsmall,?_,?_⟩
 · rcases hf with u|u<;>simp[Entry.h,u,Family.gcm]
 have hs:=hfront
 rcases hf with v|v<;>simpa[Entry.sH,v,Family.gce,w,Span.range] using hs
theorem kRt(u:kQ9 p P r)(τ:kRb a b)(hn:P≠ ⊥)
  (cost:3/100*r.G≤r.N∧303/10000*r.H≤r.N)
  (hv:kRa v P)(hs:Small p.ag9.law.phase (hEJ r v))
  (one:∃s:Script,s.kind=1∧fits p.ag9 sc s=true)
  (two:∃s:Script,s.kind=2∧fits p.ag9 sc s=true)
  (three:∃s:Script,s.kind=3∧fits p.ag9 sc s=true):
  hEI a P (hEJ r v) 0∧aAy.gil.gij sc (hEJ r v) 0:=by
 have obs:f8O p (hEJ r v):=by
  have z:=u.kRi
  exact⟨z.start,z.stop,z.count,z.af6,z.aDc,z.pay,u.side,z.degree,z.height,z.other,
   z.low,z.abu,z.plain,u.bio v hv⟩
 have hl:v≠ .weak:=by
  cases hs with
  | front hf _=>change v= .base at hf;simp[hf]
  | back hf _=>change v= .base at hf;simp[hf]
  | proper hf _=>change v= .front∨v= .full at hf;rcases hf with hf|hf<;>simp[hf]
 have pick:kRU a P (hEJ r v).family false:=
  ⟨Or.inl hv,fun e=>(hl e).elim,by simp⟩
 refine⟨pick.use τ hn cost,?_⟩
 cases hs with
 | front hf h=>
  obtain⟨s,hk,fit⟩:=one
  apply fixed obs u.start u.stop u.tax _ fit
  rw[hk];exact⟨fun _=>h,by simp,by simp⟩
 | back hf h=>
  obtain⟨s,hk,fit⟩:=two
  apply fixed obs u.start u.stop u.tax _ fit
  rw[hk];exact⟨by simp,fun _=>h,by simp⟩
 | proper hf h=>
  obtain⟨s,hk,fit⟩:=three
  apply fixed obs u.start u.stop u.tax _ fit
  rw[hk];exact⟨by simp,by simp,fun _ _=>⟨hf,h⟩⟩
end kRq
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip ahk.Dual a9c
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}{P:Ideal R}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{ls:List Bin}{p:f8P}{xx:ℕ→ℕ}
variable{a b:Certificate.Interval.gio E}{v:Family}{r:Entry}
open ahk.Geo.Flow ahk.Geo.baE aAy.fE4
namespace kRq
variable{F:R}{d:ℕ}{t:Finset K}{φ:Phase}
theorem proper(m:aAy.fE4.aKn P r)(hv:dim (ggH P)=3)
  (p:baC P F d)(hy:1≤bbi F)(hx:bbi F=1→4≤bbh F)
  (hn:ggn P F)(pk:gc8 g w t h)(tc:gdb φ h)
  (pr:φ.L≤72936)(hp:8400≤φ.proper)(hc:157≤φ.curve)
  (sub:Γ⊆t)(hon:On g w P Γ)(cnt:r.N*aae.scale≤Γ.card)
  (hr:r.N≤265)(last:r.H≤750∧r.J≤750):
  ∃v,kRa v P∧Small φ (hEJ r v):=by
 obtain⟨b,agE,hg⟩:=bound m hv p hy last
 have hh:0≤r.H:=by linarith only[agE.one,agE.au4]
 have rd:=oAt m.parent p hy
  (by by_cases h:bbi F=1<;>[exact .inr (hx h);omega])
 have rate:=oAs b.one (b.width.trans (by norm_num))
 have curve (x:ℚ):val 157*(x+38)^2*r.H≤φ.gbc x*r.H:=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (val_le.mpr hc) (sq_nonneg _)) hh
 by_cases hbig:2≤bbi F∨6≤bbh F
 · have cls:=p.full (hbig.imp_right fun u=>Or.inl ⟨hy,u⟩)
   refine⟨.full,cls,.proper (.inr rfl) ?_⟩
   intro x hx₁ hx₂
   change r.G≤x at hx₁
   change r.H≤x at hx₂
   apply le_trans _ (curve x)
   rcases le_total 48 (a7k P) with hv'|hv'
   · exact agE.qrA hr hv' (hg.trans hx₁)
   have hfc:=p.hJt m.parent.size
   have hy':=(Dual.slope.gdq (by exact_mod_cast p.xy)).trans hfc
   have hx':θ*(bbh F:ℚ)≤a7k P+1:=by
    unfold Plane.fee at hfc
    linarith only[hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (bbi F))]
   have hk:(a7k P+1)/θ≤186:=by unfold θ;linarith only[hv']
   have hs:=cnt.trans (hDy m.parent pk tc pr sub hon p hy hn b rd rate
    hx' (add_le_add hy' le_rfl) hk)
   exact agE.aaS b.hDW hs hx₂ (hg.trans hx₁)
 have hx':θ*(bbh F:ℚ)≤2:=by
  unfold θ
  linarith only[show(bbh F:ℚ)≤5 by exact_mod_cast (show bbh F≤5 by omega)]
 have hy':(bbi F:ℚ)+1≤2:=by rw[show bbi F=1 by omega];norm_num
 have hs:=cnt.trans (hDy m.parent pk tc pr sub hon p hy hn b rd rate
  hx' hy' (by norm_num[θ]))
 by_cases hb:bbg F≤18
 · have hm:10751/2000*a7k P≤r.H:=by linarith only[agE.au4,agE.one]
   have he:hDJ P≤1171/1000*(r.H-10751/2000*a7k P):=by
    linarith only[agE.agx,agE.au4,agE.one]
   have base:=oAp b.one hm he (by exact_mod_cast hb) hs
   refine⟨.base,trivial,.front rfl ?_⟩
   intro x h
   change r.H≤x at h
   have h₁:val 8400*(r.H+35)≤val φ.proper*(x+35):=
    mul_le_mul (val_le.mpr hp) (by linarith only[h]) (by linarith only[hh]) (gcn _)
   exact base.trans (mul_le_mul_of_nonneg_right (h₁.trans (le_max_right ..)) hh)
 refine⟨.front,front p hy (hx (by omega)) (by omega),.proper (.inl rfl) ?_⟩
 exact fun x _ h=>(agE.medium b.hDW hs h).trans (curve x)
end kRq
end ahk.Certificate.a9e.Section
end
end
section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open ahk.Geo ahk.Geo.ahm ahk.Dual
variable{m:avX}{w:Span}{e:Entry}{u:Bounds}{b l i n rt:ℕ}
/-- A four-by-one ticket with second degree at most eight pays its
own printed lower bound on the front coordinate at every physical window. -/
theorem vi2[bpB](hb:b≤8):
  Port.height (↑(eta bpB.b)/1000) 4 1 b (↑bpB.b/88024)≤21:=by
 have h:(b:ℚ)≤8:=by exact_mod_cast hb
 rcases qrB with ⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩<;>rw[hv,hu] <;>
  norm_num[Port.height,n9P,Plane.fee,Plane.a,θ]<;>linarith only[h]
theorem Bid.kRl[bpB](h:Bid u bpB.b 4 1 l b e.N)
  (hb:b≤8)(hw:2100000000≤w.J):
  val u.H≤val w.J∧val u.h*e.N≤val w.J:=by
 have hi:(21:ℚ)≤val w.J:=
  le_trans (by norm_num[val,unit,rat]) (val_le.mpr hw)
 have hj:=(vi2 hb).trans hi
 exact⟨h.H.trans hj,h.h.trans hj⟩
theorem kRs.cfa(s:kRs m)(hr:i≤5250000):
  m.law.pay i n≤60000000:=by
 unfold af2.pay
 split
 · exact Nat.zero_le _
 refine(min_le_left _ _).trans ?_
 let y:=i+170000
 have hp:0<y:=by unfold y;omega
 have hy:y≤5420000:=by unfold y;omega
 let d:=max (m.law.fuK*1000000) (10*m.law.slope*y+1000000*m.law.rel)
 have hd:220000*y≤d:=calc
  _=10*22000*y:=by rfl
  _≤10*m.law.slope*y:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s.slope)
  _≤d:=(Nat.le_add_right _ _).trans (le_max_right _ _)
 change y*y*m.law.goal/d≤60000000
 apply Nat.le_of_lt_succ
 apply(Nat.div_lt_iff_lt_mul ((Nat.mul_pos (by decide) hp).trans_le hd)).mpr
 calc
  y*y*m.law.goal≤y*5420000*2100000:=
   Nat.mul_le_mul (Nat.mul_le_mul_left y hy) s.goal
  _<60000001*(220000*y):=by omega
  _≤60000001*d:=Nat.mul_le_mul_left _ hd
theorem kRs.flat(s:kRs m)(hw:2100000000≤w.J)
  (hr:w.start≤5250000)(hn:0≤e.N)(he:e.N≤val 668300000)
  (u:Bounds)(i rt:ℕ):
  val (Dual.times m.law.tax.s (m.law.ga8 w u i rt).q)*e.N≤val w.J:=by
 have hw₀:w.r≤5250000:=by unfold Span.r;split<;>omega
 have hq:(m.law.ga8 w u i rt).q≤60000000:=s.cfa hw₀
 have ht:Dual.times m.law.tax.s (m.law.ga8 w u i rt).q≤126000000:=
  Nat.div_le_div_right (Nat.mul_le_mul s.tax hq)
 exact(mul_le_mul (val_le.mpr ht) he hn (gcn _)).trans
  (le_trans (by norm_num[val,unit,rat]) (val_le.mpr hw))
end ahk.Certificate.a9e.a9c.aAy.fE4
end
section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open ahk.Dual
variable{w:Span}{a:Bounds}{p:af2}{e:Entry}{v i rt:ℕ}
variable{m:avX}
/-- The ticket's printed height, rather than the actual height of the
component, controls the second limit of this particular price. -/
theorem viX
  (h:gaX p a e)(c:Component p w e)
  (mode:a.mode=1)(fam:e.family= .front)
  (d:val (p.ga8 w a i rt).q*e.N≤e.Q)
  (hh:val a.H≤val w.J∧val a.h*e.N≤val w.J)
  (ht:val (times p.tax.s (p.ga8 w a i rt).q)*e.N≤val w.J)
  (hc:e.H≤val w.C):
  (p.ga8 w a i rt).Covers e:=by
 let q:=(p.ga8 w a i rt).q
 let u:={ w with H:=w.C,reverse:=w.C }
 have old:r5z p u e a q:=by
  refine⟨d,h.limit,h.degree,h.height,h.other,h.base,h.front,h.reverse,?_,?_⟩
  · intro;omega
  exact fun _=>⟨by simp[Entry.h,fam,Family.gcm],by simpa[mode,u,Span.J] using hc⟩
 have cov:=old.face (show Component p u e from
  ⟨c.points,c.af6,c.hLi,c.pay,c.control,c.degree,c.height,c.other,c.abu⟩)
 refine⟨cov.nonneg,cov.hLi,cov.child,cov.base,cov.left,cov.direct,cov.reverse,
  cov.jet,cov.height,cov.fee,cov.first,?_⟩
 change val (if a.mode=0 then 0 else max (ratio p a.H a.h q) (times p.tax.s q))*e.N ≤
  val (if a.mode=2 then w.h else if a.mode=1 then w.J else w.H)
 simp only[mode,reduceCtorEq,Nat.reduceEqDiff,if_false,if_true]
 exact maximum c.points (maximum c.points hh.2 ((c.share d _).trans hh.1)) ht
theorem viY(s:kRs m)
  (h:gaX m.law a e)(hs:a.ready)(hc:0< m.law.tax.C)
  (hp:m.law.gaW e (fun _=>0))(hq:0≤e.Q)(c:Component m.law w e)
  (mode:a.mode=1)(fam:e.family= .front)
  (hh:val a.H≤val w.J∧val a.h*e.N≤val w.J)
  (cap:e.H≤val w.C)(left:val w.start≤e.t)
  (hw:2100000000≤w.J)(hr:w.start≤5250000)(hn:e.N≤val 668300000)
  (ok:allowed m.law w a v=true):
  gil.gii (charge m.law w a v) (fun _=>0) e e.G:=by
 let p:=m.law
 let f:=p.ga8 w a (v%16) (v/16)
 have u:cfr p a w.r (v%16) (v/16):=by unfold cfr;exact of_decide_eq_true ok
 have d:val f.q*e.N≤e.Q:=by
  by_cases hz:a.z=0
  · simp only[f,af2.ga8,if_pos hz]
    exact hp.local (w:=w) hc c.points hq left (fun _=>val_zero.le)
  exact(h.aKV hz).pay hs.1 hs.2.1 hc c.points hq left u
 have cov:f.Covers e:=
  viX h c mode fam d hh (s.flat hw hr c.points hn a _ _) cap
 have hg:val (ratio p a.G a.g f.q)*e.N≤e.G:=
  maximum c.points h.base ((c.share d _).trans h.degree)
 have hf:val f.front≤e.H:=by
  change val (if a.mode=0 then 0 else a.H)≤e.H
  split
  · exact val_zero.le.trans c.height
  exact h.height
 have hq:val (a.G/2)≤e.J:=
  (m63 _).trans ((div_le_div_of_nonneg_right h.degree (by norm_num)).trans c.abu)
 refine gil.m62 (hHS (cov.gx6 c.pay) hg h.degree) ?_
 rintro (_|_|_|_|_|i)
 · change val f.jet+val 0*e.N≤e.g
   rw[val_zero,zero_mul,add_zero]
   exact cov.jet
 · change val f.front+val 0*e.N≤e.h
   rw[val_zero,zero_mul,add_zero]
   exact cov.height
 · change val f.front+val 0*e.N≤e.H
   rw[val_zero,zero_mul,add_zero]
   exact hf
 · change val (a.G/2)+val 0*e.N≤e.J
   rw[val_zero,zero_mul,add_zero]
   exact hq
 · change val a.G+val 0*e.N≤e.G
   rw[val_zero,zero_mul,add_zero]
   exact h.degree
 change val 0+val 0*e.N≤e.J
 rw[val_zero,zero_mul,add_zero]
 exact c.other
end ahk.Certificate.a9e.a9c.aAy.fE4
end
section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open ahk.Dual
variable[bpB]
variable{m:avX}{e:Entry}{s:Script}{p:Part}
variable{tab:f8P}{B mode j i v fuel:ℕ}{sc:gil.Score}
/-- Alerts use the true clock interval.  In the small front case the
height test is discharged on the printed price itself. -/
theorem nVk.vi1(h:nVk B mode p.tag m e)
  (u:gaX m.law (aay B p.tag) e)
  (hf:(aay B p.tag).mode=1)
  (hb:val (aay B p.tag).H≤val (m.aEe p).J)
  (hc:e.J≤val (m.aEe p).C)
  (left:val (m.aEe p).start≤e.t)(end':e.t≤val (m.aEe p).time)
  (hj:p.j≤ m.n):rQH B mode p.tag (m.aEe p)=true:=by
 have low:=val_le.mp (h.floor.trans end')
 have ok:(aay B p.tag).possible (m.aEe p)=true:=by
  simp only[Bounds.possible,hf,Nat.reduceEqDiff,if_false,if_true]
  exact decide_eq_true ⟨val_le.mp hb,val_le.mp (u.other.trans hc)⟩
 simp only[rQH,Bool.and_eq_true,decide_eq_true_eq]
 refine⟨ok,low,fun q=>val_le.mp (u.other.trans (h.back q _ hj end')),
  fun q=>val_le.mp (u.height.trans (h.front q _ hj end')),?_⟩
 intro q
 constructor
 · intro he
   rcases (h.time q).1 he with ht|ht
   · exact .inl ⟨val_le.mp (left.trans ht),val_le.mp (h.floor.trans ht)⟩
   exact .inr (val_le.mp (ht.trans end'))
 exact fun he=>lt_of_not_ge fun hc=>(not_le.mpr ((h.time q).2 he)) (end'.trans (val_le.mpr hc))
structure viZ(tab:f8P) (B mode j:ℕ) (e:Entry):Prop where
 rule:kRs tab.ag9
 obs:gil.f8O tab.ag9 e
 bio:Section.idn tab e
 plain:tab.ag9.law.gaW e (fun _=>0)
 family:e.family= .front
 limit:e.N≤val 668300000
 stop:tab.ag9.tick tab.ag9.n≤5250000
 alZ:gaX tab.ag9.law (aay B j) e
 alert:nVk B mode j tab.ag9 e
 ticket:∃l b,b≤8∧Bid (aay B j) B 4 1 l b e.N
theorem viZ.vgE(h:viZ tab bpB.b mode j e)
  (hp:Within bpB.b tab.ag9 e j p)
  (ok:leaf bpB.b mode tab.ag9 sc p v=true):gil.gij sc e e.G:=by
 have path:=show vgD bpB.b j p.tag from hp.path
 obtain⟨hr,hc,_⟩:=child path.1 path.2
 have aKV:=h.alZ.parent h.obs.count hc
 have a:=h.alert.parent path.1 path.2
 have f:(aay bpB.b p.tag).mode=1:=by
  have t:=aKV.kind.symm.trans h.family
  unfold Bounds.family at t
  split_ifs at t<;>first | assumption | contradiction
 obtain⟨_,_,_,_,_,hC,hJ⟩:=h.bio _ hp.stop hp.after
 obtain⟨l,b,hb,bid⟩:=h.ticket
 have floor:2100000000≤(tab.ag9.aEe p).J:=h.rule.floor p.j hp.stop
 have printed:=(bid.weaken hc h.obs.count).kRl hb floor
 have hit:=a.vi1 aKV f printed.1 hJ hp.before hp.after hp.stop
 simp only[leaf,hit,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at ok
 have hg:=(show(0:ℚ)≤1 from by norm_num).trans h.obs.degree
 have h₀:=div_nonneg hg (show(0:ℚ)≤2 by norm_num)
 have c:Component tab.ag9.law (tab.ag9.aEe p) e:=
  ⟨h.obs.count,h.obs.af6,hp.after,h.obs.pay,h.obs.control,hg,
   h₀.trans h.obs.low,h₀.trans h.obs.abu,h.obs.abu⟩
 have ht:=val_le.mp (hp.before.trans (h.obs.stop.trans (val_le.mpr h.stop)))
 exact⟨_,_,viY h.rule aKV hr h.obs.tax h.plain h.obs.aDc c f h.family
  printed hC hp.before floor ht h.limit ok.1,ok.2⟩
theorem viZ.sound(h:viZ tab bpB.b mode j e)
  (hp:Within bpB.b tab.ag9 e j p)
  (ok:run bpB.b mode tab.ag9 sc s fuel p i=true):gil.gij sc e e.G:=by
 induction fuel generalizing p i with
 | zero=>contradiction
 | succ n ih=>
   rw[run] at ok
   split at ok
   · exact h.vgE hp ok
   simp only[Bool.and_eq_true] at ok
   rcases hp.branch ok.1.1 with v|v
   · exact ih v ok.1.2
   exact ih v ok.2
theorem viZ.vgz(h:viZ tab bpB.b mode j e)
  (gb4:Path (aay bpB.b) j (nVC s.kind))
  (hc:fits bpB.b mode tab.ag9 sc s fuel=true):
  gil.gij sc e e.G:=by
 simp only[fits,Bool.and_eq_true,decide_eq_true_eq] at hc
 obtain⟨⟨_,_,hs⟩,hr⟩:=hc
 refine h.sound (s:=s) (i:=0) (p:=tab.ag9.hHU s) (fuel:=fuel)
  ⟨Nat.zero_le _,le_rfl,h.obs.start,h.obs.stop,?_,fun h=>by omega,fun h=>by omega⟩ hr
 change vgD bpB.b j s.first
 rw[hs]
 refine⟨gb4,?_⟩
 simp only[nVC,Bool.cond_eq_ite]
 split_ifs<;>decide
end ahk.Certificate.a9e.a9c.aAy.fE4
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.fE4
open baw baw.baA baw.avW abk.Geometry Module
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow ahk.Dual ahk.Geo.ahm
open ahk.Geo.ahm.Sea.gcS ahk.Certificate.a9e.Section
open scoped Classical
variable[bpB]
variable{P:Ideal R}{F:R}{H:Raw}{d:ℕ}{e:Entry}
variable{ak5:f8P}{mode j:ℕ}{sc:gil.Score}
theorem aKn.vi0(h:aKn P e)(p:baC P F d)
  (hv:dim (ggH P)=3)
  (family:e.family=ahm.family (bbh F) (bbi F) (bbg F))
  (pay:Projection ak5.ag9.law e (bbh F) (bbi F))
  (back:kQ6 ak5.ag9 e P)(front:kQ8 ak5.ag9 e P)
  (small:kRs ak5.ag9)
  (obs:gil.f8O ak5.ag9 e)(cap:idn ak5 e)
  (plain:ak5.ag9.law.gaW e (fun _=>0))
  (hf:e.family= .front)(hn:e.N≤val 668300000)
  (stop:ak5.ag9.tick ak5.ag9.n≤5250000)
  (hx:bbh F=4)(hy:bbi F=1)(hb:bbg F≤8)
  (scripts:kRr mode ak5.ag9 sc)
  (c:anK bpB.b (bbh F) (bbi F) (bbf F) (bbg F) e.N e.t):
  gil.gij sc e e.G:=by
 obtain⟨k,j,hk,hk',gb4,aav,ticket⟩:=c
 obtain⟨s,fuel,hs,hc⟩:=scripts k hk hk'
 rw[←hs] at gb4
 have alert:nVk bpB.b mode j ak5.ag9 e:=
  ticket.vfX (fun ha=>back (viV p ha))
   (fun hi=>front (viW p hi)) (fun x _=>by omega)
 have alZ:=h.agx p hv family pay aav
 rw[hx,hy] at aav
 have akE:viZ ak5 bpB.b mode j e:=
  ⟨small,obs,cap,plain,hf,hn,stop,alZ,alert,_,_,hb,aav⟩
 exact akE.vgz gb4 hc
end ahk.Certificate.a9e.a9c.aAy.fE4
namespace ahk.Certificate.a9e.Section.gin
open baw baw.baA baw.avW abk.Geometry Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual ahk.Geo.ahm
open ahk.Certificate.a9e.a9c.aAy.fE4
open ahk.Geo.ahm.Sea ahk.Geo.ahm.Sea.gcS
open scoped Classical
variable[bpB]
variable{P:Ideal R}{F:R}{d:ℕ}{z:Entry}
variable{g f:a5j}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
variable{r:I→K}{B V:Polynomial K}{a:ℕ}
variable{C G M:ℕ}{net:Net Ω (Fin 5)}{E:ℚ}{tab:aeP (Dual.val M)}
variable{i:Bin}{ak5:f8P}{mode:ℕ}{sc:aAy.gil.Score}
variable{ayn:Finset (Ideal R)}{row:Ideal R→Entry}
theorem vgP(ags:vgd bpB.b)(q:gin g w t Γ h P (row P))
  (reg:kRT net C E i ayn hGo row)(hp:P∈ayn)
  (hax:hGo P=true)(he:E=kRw)
  (ss:hEY net G C E tab)(hM:11168834≤M)
  (p:baC P F d)(v:bay P F H)(hv:dim (ggH P)=3)
  (c:Chord r g t B V f a w)(agree:∀u∈t,178276≤(marks r (g u)).card)
  (hl:a+1097≤B.natDegree)(hu:B.natDegree+a≤1144)
  (hroot:kRp.kRy (kRp.kRz bpB.b) ≤
   baw.Lift.d3g.d3i B)
  (h51:bbh F=5→ bbi F=1→ gim (bbf F) (bbg F) (row P).N)
  (family:(row P).family=ahm.family (bbh F) (bbi F) (bbg F))
  (ht:(row P).t=hE5 i net C P)
  (tax:0<ak5.ag9.law.tax.C)(lo:val (ak5.ag9.tick 0)≤(row P).t)
  (hi:(row P).t≤val (ak5.ag9.tick ak5.ag9.n))
  (stop:ak5.ag9.tick ak5.ag9.n≤5250000)
  (kRA:kRo P→interval mode (hE5 i net C P))
  (pay:Projection ak5.ag9.law (row P) (bbh F) (bbi F))
  (back:kQ6 ak5.ag9 (row P) P)(front:kQ8 ak5.ag9 (row P) P)
  (small:kRs ak5.ag9)
  (kRl:(row P).family= .front→ bbh F≤4→hXb.a6J P →
   (row P).N≤val 668300000→aAy.gil.f8O ak5.ag9 (row P) ∧
    idn ak5 (row P)∧ak5.ag9.law.gaW (row P) (fun _=>0))
  (normal:((row P).family= .front→hXb.h4n P)→f8O ak5 (row P))
  (scripts:kRr mode ak5.ag9 sc):
  aAy.gil.gij sc (row P) (row P).G:=by
 have m:=ajs reg hp hax p he
 obtain⟨hy,hx,ha,hb⟩:=q.viS m hax ss hM p v hv ht (hi.trans (val_le.mpr stop))
 have axis:=m.current p v hy ht
 have hit (h₀:0≤(row P).N) (h₁:(row P).N≤265):=
  q.vgB ags ss hM axis axis.plane v m.parent.asH hy hx
   (ha.trans (by decide)) (hb.trans (by decide)) h₀ h₁ c agree hl hu hroot h51
   (q.viQ p v m.parent.asH c agree hl hu)
   (fun _=>q.viU p v m.parent.asH hy (ha.trans (by decide)) (hb.trans (by decide)))
 by_cases kRf:(row P).family= .front→hXb.h4n P
 · have obs:=normal kRf
   refine m.vgz p hv family pay obs tax lo hi back front ?_ scripts (hit obs.count obs.af6)
   intro high
   rw[ht]
   exact kRA ⟨m.parent,F,H,d,p,v,hy,high⟩
 push Not at kRf
 obtain⟨hf,nh⟩:=kRf
 obtain⟨hx',hy',hs,hn⟩:=(q.vgC p v m.parent.asH hy hx (ha.trans (by decide))
  family hf).resolve_right nh
 have h8:bbg F≤8:=by
  by_contra! h'
  exact nh ⟨F,d,p,hy,Or.inl ⟨hx'.ge,by omega⟩⟩
 obtain⟨obs,bio,plain⟩:=kRl hf hx'.le hs hn
 exact m.vi0 p hv family pay back front small obs bio plain hf hn stop
  hx' hy' h8 scripts (hit obs.count obs.af6)
end ahk.Certificate.a9e.Section.gin
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section.gin
open baw baw.baA baw.avW abk.Geometry Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual ahk.Geo.ahm
open ahk.Certificate.a9e.a9c.aAy.fE4
open ahk.Geo.ahm.Sea ahk.Geo.ahm.Sea.gcS
open scoped Classical
variable[bpB]
variable{P:Ideal R}{F:R}{d:ℕ}{z:Entry}
variable{g f:a5j}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
variable{r:I→K}{B V:Polynomial K}{a:ℕ}
variable{C G M:ℕ}{net:Net Ω (Fin 5)}{E:ℚ}{tab:aeP (Dual.val M)}
variable{i:Bin}{ak5:f8P}{mode:ℕ}{sc:aAy.gil.Score}
variable{ayn:Finset (Ideal R)}{row:Ideal R→Entry}
theorem kRV(q:gin g w t Γ h P (row P))
  (reg:kRT net C E i ayn hGo row)(hp:P∈ayn)
  (hax:hGo P=true)(he:E=kRw)
  (ss:hEY net G C E tab)(hM:11168834≤M)
  (p:baC P F d)(v:bay P F H)(hv:dim (ggH P)=3)
  (c:Chord r g t B V f a w)(agree:∀u∈t,178276≤(marks r (g u)).card)
  (hl:a+1097≤B.natDegree)(hu:B.natDegree+a≤1144)
  (hroot:kRp.kRy (kRp.kRz bpB.b) ≤
   baw.Lift.d3g.d3i B)
  (h51:bbh F=5→ bbi F=1→ gim (bbf F) (bbg F) (row P).N)
  (family:(row P).family=ahm.family (bbh F) (bbi F) (bbg F))
  (ht:(row P).t=hE5 i net C P)
  (tax:0<ak5.ag9.law.tax.C)(lo:val (ak5.ag9.tick 0)≤(row P).t)
  (hi:(row P).t≤val (ak5.ag9.tick ak5.ag9.n))
  (stop:ak5.ag9.tick ak5.ag9.n≤5250000)
  (kRA:kRo P→interval mode (hE5 i net C P))
  (pay:Projection ak5.ag9.law (row P) (bbh F) (bbi F))
  (back:kQ6 ak5.ag9 (row P) P)(front:kQ8 ak5.ag9 (row P) P)
  (small:kRs ak5.ag9)
  (kRl:(row P).family= .front→ bbh F≤4→hXb.a6J P →
   (row P).N≤val 668300000→aAy.gil.f8O ak5.ag9 (row P) ∧
    idn ak5 (row P)∧ak5.ag9.law.gaW (row P) (fun _=>0))
  (normal:((row P).family= .front→hXb.h4n P)→f8O ak5 (row P))
  (scripts:kRr mode ak5.ag9 sc):
  aAy.gil.gij sc (row P) (row P).G:=
 vgP cfu q reg hp hax he ss hM p v hv c agree hl hu hroot h51
  family ht tax lo hi stop kRA pay back front small kRl normal scripts
end ahk.Certificate.a9e.Section.gin
end
end
section
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE a9c ahk.Dual
open scoped Classical
variable{g:a5j}{w:K}{t Γ Δ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable{N:Net Ω (Fin 5)}{G C M f k:ℕ}{E:ℚ}{D:Interval.gio E}
variable{L:aeP (value M)}{i j:Bin}{cut:K→Ideal R}{b:f8P}
variable{d8m:List Bin}
theorem Regular.hGM(pick:Ideal R→Family)(q:Regular N C i j g w t Δ cut)
  (s:hD7 N G C E L f d8m i j)
  (hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (o:hEH b (hFn N C i E Δ cut pick P)):
  let y:=hFn N C i E Δ cut pick P
  y.N*f8Q.scale+586300000000*y.H+41700000000*y.J≤(fiber Δ (aSG N C i cut) P).card:=by
 let y:=hFn N C i E Δ cut pick P
 have ha:0≤ ∑A∈hGf (hGd Δ cut) (hFq N C i) P,hF9 N C i A:=by
  apply sum_nonneg
  intro A hA
  have hc:=q.kid (mem_filter.mp hA).1
  unfold hF9
  split
  · exact hG1 hc.2.2.1
  next hn=>
   have hd:=(hc.2.2.2.resolve_right (fun h=>hn h.1)).2.size
   have h₁:0≤hGL A:=gdM (l:=[T]) (by simpa[hEW] using hGD) hd.le
   have h₂:=ggN hd.le
   have h₃:=hGJ hd.le
   have h₄:0≤hG2 (hE5 i N C (hFq N C i A)):=by
    have h₅:=(hFo N C i A).low q.time hc.1 hc.2.2.1
    norm_num[hG2,hGU,value,rat] at h₅ ⊢
    linarith only[h₅]
   unfold hGV
   positivity
 have hb:0≤y.H:=by
  simp only[y,hFn,ite_eq_right hn]
  exact hEb.hF7 s.hFy.scale.aaS (q.hFr hp hn).1
 have hy:0<y.N:=(mul_nonneg (Dual.gcn _) hb).trans_lt o.2.2.1
 have hv:hGh E P=586300000000*y.H+41700000000*y.J:=by
  simp only[y,hFn,hGh,hGg,ite_eq_right hn]
 have hc:586300000000*y.H+41700000000*y.J≤ max 0 (hGO N C i E Δ cut P):=
  hv.ge.trans ((le_add_of_nonneg_right ha).trans (le_max_right ..))
 dsimp only
 rw[add_assoc]
 apply(add_le_add le_rfl hc).trans
 unfold y at hy
 unfold hFn at hy ⊢
 simp only at hy ⊢
 unfold hGX at hy ⊢
 rw[max_eq_right ((lt_max_iff.mp hy).resolve_left (lt_irrefl _)).le]
 rw[div_mul_cancel₀ _ f8Q.Frame.gj8.ne',sub_add_cancel]
private theorem hGQ{U V x₀:ℚ}(h:0<V)(W:ℚ):
  U*x₀=4*V*(U*(W/2+x₀/(4*V))-U*W/2):=by
 field_simp
 ring
theorem hGS(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(E:ℚ)(Δ:Finset K)
  (cut:K→Ideal R)(pick:Ideal R→Family)(hn:P≠ ⊥):
  let y:=hFn N C i E Δ cut pick P
  let m:=akY (hGo P) E
  m*a7k P=y.G∧m*hDJ P=4*hD6.B*(y.H-y.G/2) ∧
  m*ggq P=4*hD6.A*(y.J-y.G/2):=by
 simp only[hFn,ite_eq_right hn,hGk.a9j,hGk.H]
 refine⟨trivial,hGQ hD6.hEi _,?_⟩
 have ha:hFU.β=hD6.A:=by
  change ((4000000:ℕ):ℚ)/88024=4000000/88024
  norm_num
 rw[ha]
 exact hGQ (show 0<hD6.A by norm_num[hD6.A]) _
private theorem hGN{m n H d:ℚ}(he:14≤E)(hd:0≤d)
  (hh:0≤H)(hm:10751/1000*m≤E*n)(hu:E*d=4*m*H):
  d≤4*n*H∧10751/1000*d≤4*n*H:=by
 have h:10751/1000*d≤4*n*H:=by
  apply le_of_mul_le_mul_left _ (show 0<E by linarith only[he])
  linarith only[hu,mul_le_mul_of_nonneg_right hm hh]
 exact⟨by linarith only[hd,h],h⟩
theorem Regular.hGW(pick:Ideal R→Family)(q:Regular N C i j g w t Δ cut)
  (s:hD7 N G C E L f d8m i j)
  (hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (o:hEH b (hFn N C i E Δ cut pick P))
  (last:(hFn N C i E Δ cut pick P).H≤750 ∧
   (hFn N C i E Δ cut pick P).J≤750)
  (ha:gip.Agreement g w t h)(lo:1097≤h)(hi:h≤1144)
  (he:14≤E)(hax:hGo P=true):
  gin g w t (fiber Δ (aSG N C i cut) P) h P (hFn N C i E Δ cut pick P):=by
 have par:=(q.hFr hp hn).1
 have hG:=hDI par
 have hI:0≤hDJ P:=
  div_nonneg (gdM ((hDS hDM geD).cons hDM) par.size.le) (by norm_num)
 have hJ:0≤ggq P:=
  div_nonneg (gdM ((hDS hDM hGD).cons hDM) par.size.le) (by norm_num)
 obtain⟨hg,h₁,h₂⟩:=hGS N C i E Δ cut pick hn
 simp only[hax,akY,if_true] at hg h₁ h₂
 obtain⟨_,hf,hb⟩:=(q.hGt E pick s.hFQ.gap).hGm hp hn s.hFy.scale.aaS
 have hf':10751/1000*hD6.B≤E*hDi.B:=by
  have hB:(bpB.b:ℚ)≤343392:=by exact_mod_cast bpB.range.2
  norm_num[hD6.B,hDi.B]
  linarith only[he,hB]
 have hb':10751/1000*hD6.A≤E*hDi.A:=by
  norm_num[hD6.A,hDi.A]
  linarith only[he]
 have a₁:=hGN he hI (sub_nonneg.mpr hf) hf' h₁
 have a₂:=hGN he hJ (sub_nonneg.mpr hb) hb' h₂
 refine⟨par,q.hGZ,fun z hz=>q.sub (hGb.mp hz).1,ha,⟨lo,by omega⟩,
  (le_div_iff₀ f8Q.Frame.gj8).mp (hGY _ _),q.hGM pick s hp hn o,
  (le_mul_of_one_le_left hG (show 1≤E by linarith only[he])).trans_eq hg,a₁.1,a₂.1,
  fun _=>⟨?_,a₁.2,a₂.2⟩,hf,hb,last.1.trans (by norm_num),last.2.trans (by norm_num),
  o.2.2.1,o.2.2.2,fun hno=>False.elim (by simp[hax] at hno)⟩
 exact(mul_le_mul_of_nonneg_right (show 10751/1000≤E by linarith only[he]) hG).trans_eq hg
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.a9c
open ahk.Dual
namespace hFE
theorem dF4(f:Tax)(hl:f.L=30996)(hu:f.ajE=1670000000)
  (ha:f.A=entry 43 0x151efe64a772a362647c2d5450f58fef5a851b5122534fcb17e61da9e32719ea6d375eaefb69a6276c75bfd490ecca8aa6859cd9e355cbfa3f445b0)
  (hb:f.U=entry 31 0x183c844baff2c960decc542bbb4b06d371c0f542dccc6ceda4a01abb1d2820959cf32d69504b9b00000000):dZu f:=by
 unfold dZu
 rw[hl,hu,ha,hb]
 decide+kernel
end hFE
namespace hFD
open hFE
open ahk.aae (scale p p_pos gj8)
variable{d r x y:ℚ}{i:ℕ}{q:af2}{C:Dual.avX}
open hD9
variable{e:Entry}{b:Bounds}{E z f' u:ℚ}
theorem cost(hd:0<d)(hr:0<r)(hs:C.Span q.phase (val 101000000*d))
  (ht:(x-y*d)*val 101000000*p≤a5d (q.tax.L*(val 101000000*d))*scale)
  (hn:f'*max 0 (d-b.tick)≤C.n)(hz:z≤C.N)(hz':0≤z)
  (hx:val b.z*z≤hD6.B*f'):
  max 0 (ga7 x (val b.z) b.tick r d-y*r)*z≤r*(Card.mass C):=by
 have hc:(x/d-y)*C.N≤C.H:=by
  apply le_of_mul_le_mul_right _ (mul_pos (val_pos (show 0<101000000 by decide)) p_pos)
  apply le_of_mul_le_mul_right _ hd
  change a5d (q.tax.L*(val 101000000*d))*C.N*scale≤val 101000000*d*p*C.H at hs
  field_simp
  linarith only[hs,mul_le_mul_of_nonneg_right ht C.afs]
 have hm:(x/d-y)*z≤C.H:=by
  rcases le_total 0 (x/d-y) with ha|ha
  · exact(mul_le_mul_of_nonneg_left hz ha).trans hc
  exact(mul_nonpos_of_nonpos_of_nonneg ha hz').trans C.height
 rw[max_mul_of_nonneg _ _ hz',zero_mul]
 apply max_le (mul_nonneg hr.le (hEC C))
 unfold ga7 Card.mass
 rw[←div_mul_eq_mul_div]
 have h₁:=mul_le_mul_of_nonneg_right hx (le_max_left 0 (d-b.tick))
 have h₂:=mul_le_mul_of_nonneg_left hn hD9.hEi.le
 linarith only[mul_le_mul_of_nonneg_left hm hr.le,mul_le_mul_of_nonneg_left h₁ hr.le,
  mul_le_mul_of_nonneg_left h₂ hr.le]
theorem hFJ(hd:0<d)(hc:d*r≤val q.tax.C)(hs:C.Span q.phase (val 101000000*d))
  (hn:f'*max 0 (d-b.tick)≤C.n)(hz:z≤C.N)(hz':0≤z)
  (hx:val b.z*z≤hD6.B*f')(hf:hD9.Frame q.phase E)(ha:gaV e r)
  (h:dZu q.tax)(hi:1≤ i)(hj:i≤10)(hu:u≤q.lower b i r d):
  u*z≤Card.q C E e.t:=by
 apply(mul_le_mul_of_nonneg_right hu hz').trans
 unfold af2.lower
 rw[mul_assoc]
 have h₁:val q.tax.axis*(r*Card.mass C)≤Card.q C E e.t:=by
  apply(le_div_iff₀ (hD9.norm_pos hf.positive)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_right ha.2.2 (hEC C))
  have hf':val q.tax.axis*hD9.norm E≤1:=hf.axis
  linarith only[mul_le_mul_of_nonneg_right hf' (mul_nonneg ha.2.1.le (hEC C))]
 apply le_trans _ h₁
 apply mul_le_mul_of_nonneg_left _ (gcn _)
 rw[max_mul_of_nonneg _ _ hz',min_mul_of_nonneg _ _ hz']
 refine max_le ?_ (cost hd ha.2.1 hs (gxr hd hc h) hn hz hz' hx)
 have hs':=support hd h hi hj
 rcases min_choice (val (q.tax.A 0)-val (q.tax.U 0)*d) (val (q.tax.A i)-val (q.tax.U i)*d) with h₀|h₀
 · rw[h₀] at hs'
   exact min_le_of_left_le (cost hd ha.2.1 hs hs' hn hz hz' hx)
 rw[h₀] at hs'
 exact min_le_of_right_le (cost hd ha.2.1 hs hs' hn hz hz' hx)
open Plane
variable{j:ℚ}
theorem ag9(hs:C.hFF q.phase x y j)(hf:hD9.Frame q.phase E)
  (hc:Card.Cartesian C q.phase E e.t)(ha:gaV e r)
  (hxy:y≤x)(hy:1≤y)(hj:0≤j)(hn:j≤C.n)
  (he:f'=fee θ x y)(h₆:f'/θ+1≤b.tick)
  (hz:z≤C.N)(hz':0≤z)(hx:val b.z*z≤hD6.B*f')
  (h:dZu q.tax)(hi:1≤ i)(hi':i≤10)
  (hu:∀d,0<d→d*r≤val q.tax.C→u≤q.lower b i r d):
  u*z≤Card.q C E e.t:=by
 let D:=(E+2)/(e.t-val 215000)
 let d:=min D (hFE.narrow j f')
 have hd:0<D:=div_pos (by linarith only[hf.positive]) (hD9.aNJ ha)
 have hp:0<f':=by linarith only[hy,he,slope.gdq hxy]
 have hw:=agE hxy hy hj he
 have hv:0<hFE.narrow j f':=by linarith only[hw.horizontal,hxy,hy]
 have ht:d*r≤val q.tax.C:=by
  have h₁:d*r≤D*(e.t-val 215000):=mul_le_mul (min_le_left _ _) ha.2.2 ha.2.1.le hd.le
  unfold D at h₁
  rw[div_mul_cancel₀ _ (hD9.aNJ ha).ne'] at h₁
  have h₂:1≤val 101000000:=by norm_num[val,unit,Certificate.rat]
  exact h₁.trans ((le_mul_of_one_le_left (by linarith only[hf.positive]) h₂).trans hf.ga9)
 have hn':f'*max 0 (d-b.tick)≤C.n:=by
  have h₂:d≤hFE.narrow j f':=min_le_right _ _
  unfold hFE.narrow at h₂
  have h₃:d-b.tick≤j/f':=by linarith only[h₆,h₂]
  rw[mul_max_of_nonneg _ _ hp.le,mul_zero]
  exact max_le C.degree ((mul_le_mul_of_nonneg_left h₃ hp.le).trans
   ((mul_div_cancel₀ j hp.ne').le.trans hn))
 have hd':0<d:=lt_min hd hv
 refine hFJ hd' ht ?_ hn' hz hz' hx hf ha h hi hi' (hu d hd' ht)
 rcases min_choice D (hFE.narrow j f') with h₁|h₁
 · change d=D at h₁
   rw[h₁]
   exact hc.1
 · change d=hFE.narrow j f' at h₁
   rw[h₁]
   exact hs _ hw
end hFD
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open scoped Classical
variable{M G C f h height:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:a5j}{w:K}{t Γ:Finset K}
variable{e:Entry}{c:Children N C i j}{a:Bounds}
theorem hDZ.hFH(u:hDZ c g w t E e)(q:hD8 g w t N C i j E p)
  (he:0≤e.N)
  (hx:∀J∈u.nodes,c.dim J=1→ ∀r,gaV e r→ ∀m,1≤ m→m≤10 →
   ∀z,(∀d,0<d→d*r≤val p.ag9.law.tax.C→z≤p.ag9.law.lower a m r d) →
   z*min e.N (c.afs J (u.fibre J))≤c.hEd E J):
  p.ag9.law.gaP a e:=by
 intro r hr m hm hm' z hz
 have hl:0≤p.ag9.law.limit r:=by
  unfold af2.limit
  exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
 have hp:0≤p.ag9.law.dHd z r:=
  le_min hl (le_max_of_le_left (p.ag9.law.phase.hEa hr.2.1.le))
 have ht:=hFI he (fun _ _=>le_max_left ..) (u.count hr.1)
 apply(mul_le_mul_of_nonneg_left ht hp).trans
 apply le_trans _ u.agx
 rw[mul_sum]
 apply sum_le_sum
 intro J hj
 have hn:0≤c.afs J (u.fibre J):=le_max_left ..
 have hle:=mul_le_mul_of_nonneg_left (min_le_right e.N (c.afs J (u.fibre J))) hp
 rcases c.valid J (u.some hj) with ⟨hd,_⟩|⟨hd,_⟩
 · apply hle.trans
   apply(mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans
   have hh:value 900000≤c.hEc J+value 215000:=by rw[u.time J hj,sub_add_cancel];exact hr.1.le
   have hh':r≤c.hEc J:=by rw[u.time J hj];exact hr.2.2
   have hx':=q.lines c J (u.some hj) hd _ (u.subset J hj) (u.afe J hj) hh r hr.2.1 hh'
   simpa only[Children.afs,Children.ajE,Children.hEd,hd,zero_ne_one,if_false,
    hDi.gxr,hD6.due] using hx'
 · apply(mul_le_mul_of_nonneg_right (min_le_right _ _) (le_min he hn)).trans
   rw[max_mul_of_nonneg _ _ (le_min he hn)]
   exact max_le ((mul_le_mul_of_nonneg_left (min_le_right _ _) (p.ag9.law.phase.hEa hr.2.1.le)).trans
    (q.face c J (u.some hj) hd _ (u.subset J hj) (u.afe J hj) e r hr (u.time J hj)))
    (hx J hj hd r hr m hm hm' z hz)
end ahk.Certificate.a9e.a9c
end
end
section
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open scoped Classical
variable{M G C f h:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:a5j}{w:K}{t Γ:Finset K}
variable{e:Dual.Entry}{c:Children N C i j}
open ahk.Dual
variable{P:Ideal R}{F:R}{d:ℕ}{d8m:List Bin}
theorem hDZ.hHj(u:hDZ c g w t E e)(s:hD7 N G C E L f d8m i j)
  (pk:gc8 g w t h)(lo:1097≤h)(hi:h≤1144)
  (good:hD3 p.ag9.law E)(hM:5411000≤M)
  (hl:p.ag9.law.hi=i.hi)(hc:hFE.dZu p.ag9.law.tax)(he:0≤e.N)
  (aCG:∀J∈u.nodes,P≤J)(pl:baC P F d)(hy:1≤bbi F):
  aAy.fE4.Projection p.ag9.law e (bbh F) (bbi F):=by
 intro a hq hx
 have srv:=hEg pk lo hi good s hM hl
 have frame:=hD9.frame good.2.1
 have arY:=good.arY lo hi
 have ht:i.hi≤8420:=hl.ge.trans good.2.2.1
 apply u.hFH srv he
 intro J hj hd r hr m hm hm' z hz
 have π:=u.ak5 s good lo hi pk hl hM hj hd hr.1
 have hvalid:=c.valid J (u.some hj)
 rw[hd] at hvalid
 have hp:hEX J:=(hvalid.resolve_left (by simp)).2
 have ga9:=hD9.hFM (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk arY frame
  (u.subset J hj) (u.afe J hj)
 have h₀:=π.hHo pl.prime (aCG J hj pl.mem) pl.free hy
 let B:=hF6 J π.size.le (u.fibre J).card
 have hq':=hFD.ag9 (z:=min e.N B.N) h₀ frame ga9 hr (by exact_mod_cast pl.xy)
  (by exact_mod_cast hy) (hF5 (hHn π.prime π.size π.dGM true).le)
  (hHm π.prime π.size π.dGM true) rfl hq (min_le_right _ _) (le_min he B.afs)
  ((mul_le_mul_of_nonneg_left (min_le_left _ _) (gcn a.z)).trans hx) hc hm hm' hz
 unfold hD9.Card.q at hq'
 unfold Children.afs Children.ajE Children.hEd
 rw[hd,if_pos rfl,u.time J hj]
 change _≤(e.t-value 215000)*((hFY J+hD6.B*hFx J)/hD9.norm E)
 rw[←mul_div_assoc]
 exact hq'
end ahk.Certificate.a9e.a9c
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo a9c f8Q
open scoped Classical
variable{N:Net Ω (Fin 5)}{C G M k f e h:ℕ}{L:aeP (value M)}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{i j:Bin}{A:Ideal R}{E:ℚ}
open ahk.Dual
variable{b:f8P}{r:Entry}{D:Certificate.Interval.gio E}{P:Ideal R}
theorem Regular.hHl{d8m:List Bin}{F:R}{d:ℕ}(pick:Ideal R→Family)
  (q:Regular N C i j g w Γ Δ cut)(s:hD7 N G C E L f d8m i j)
  (hp:P∈hFt N C i Δ cut)
  (pk:gc8 g w Γ h)(lo:1097≤h)(hi:h≤1144)
  (good:hD3 b.ag9.law E)(hM:5411000≤M)
  (hl:b.ag9.law.hi=i.hi)(hc:hFE.dZu b.ag9.law.tax)
  (pl:baC P F d)(hy:1≤bbi F):
  aAy.fE4.Projection b.ag9.law (hFn N C i E Δ cut pick P) (bbh F) (bbi F):=by
 exact(q.hE3 pick s hp).hHj s pk lo hi good hM hl hc
  ((q.hGt E pick s.hFQ.gap).afs P hp) (q.hFz pick s hp .base) pl hy
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip ahk.Dual a9c
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}{P:Ideal R}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{ls:List Bin}{p:f8P}{xx:ℕ→ℕ}
variable{a b:Certificate.Interval.gio E}{v:Family}{r:Entry}
open ahk.Geo.Flow ahk.Geo.baE aAy.fE4 ahk.Geo.ahm
open ahk.Geo.ahm.Sea ahk.Geo.ahm.Sea.gcS
variable{F:R}{d:ℕ}{t:Finset K}{H:Raw}
variable{u:I→K}{B V:Polynomial K}{f₀:a5j}{z:ℕ}
theorem gin.giq(q:gin g w t Γ h P r)
  (p:baC P F d)(v:bay P F H)
  (lt:dQI P)(c:Chord u g t B V f₀ z w)
  (agree:∀x∈t,178276≤(marks u (g x)).card)
  (hl:z+1097≤B.natDegree)(hu:B.natDegree+z≤1144)
  (hx:bbh F=5)(hy:bbi F=1):
  gim (bbf F) (bbg F) r.N:=by
 obtain⟨ha,hb⟩:=ahm.gir p v lt (by omega)
 have s:ahl.dZP.aeT u g t B V f₀ z w Γ P F d H:=
  ⟨c,agree,hl,hu,q.subset,hx,hy,ha,hb,q.cover,p,v,lt⟩
 have pay (k:ℕ) (he:Γ.card<k*100000000000000):
   r.N≤Dual.val (k*10000000):=by
  have ht:=q.count.trans (Nat.cast_le.mpr he.le)
  norm_num[f8Q.scale,Dual.val,Dual.unit,Certificate.rat] at ht ⊢
  linarith only[ht]
 exact⟨fun a b=>pay 682 (s.a4b a b),
  fun a b b'=>pay 680 (s.quarter a b b'),
  fun a b b'=>pay 540 (s.lower a b b'),
  fun a b b'=>pay 560 (s.upper a b b')⟩
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip ahk.Dual a9c
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}{P:Ideal R}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{ls:List Bin}{p:f8P}{xx:ℕ→ℕ}
variable{a b:Certificate.Interval.gio E}{v:Family}{r:Entry}
open ahk.Geo.Flow ahk.Geo.baE aAy.fE4 ahk.Geo.ahm
open ahk.Geo.ahm.Sea ahk.Geo.ahm.Sea.gcS
variable{F:R}{d:ℕ}{t:Finset K}{H:Raw}
variable{u:I→K}{B V:Polynomial K}{f₀:a5j}{z mode:ℕ}
variable{row:Ideal R→Entry}{ayn:Finset (Ideal R)}{sc:aAy.gil.Score}
theorem gin.kRv(q:gin g w t Γ h P (row P))
  (reg:kRT N C E i ayn hGo row)(hp:P∈ayn)(hn:P≠ ⊥)
  (hax:hGo P=true)(he:E=kRw)
  (s:hEY N G C E L)(hM:11168834≤M)
  (pl:baC P F d)(v:bay P F H)(hv:dim (ggH P)=3)
  (c:Chord u g t B V f₀ z w)(agree:∀x∈t,178276≤(marks u (g x)).card)
  (hl:z+1097≤B.natDegree)(hu:B.natDegree+z≤1144)
  (hroot:kRp.kRy (kRp.kRz bpB.b) ≤
   baw.Lift.d3g.d3i B)
  (family:(row P).family=ahm.family (bbh F) (bbi F) (bbg F))
  (ht:(row P).t=hE5 i N C P)(τ:kRb a b)
  (cost:3/100*(row P).G≤(row P).N∧303/10000*(row P).H≤(row P).N)
  (info:kQ7 p i)(k:kQ9 p P (row P))
  (kRA:kRo P→interval mode (hE5 i N C P))
  (pay:Projection p.ag9.law (row P) (bbh F) (bbi F))
  (small:kRs p.ag9)(scripts:kRr mode p.ag9 sc):
  hEI a P (row P) (row P).G∧aAy.gil.gij sc (row P) (row P).G:=by
 have m:=ajs reg hp hax pl he
 have u:kRU a P (row P).family true:=by
  rw[family]
  exact q.kRW m hax s hM pl v hv ht (k.stop.trans (val_le.mpr info.bound)) τ true
 have eq:hEJ (row P) (row P).family=row P:=rfl
 refine⟨u.use τ hn cost,q.kRV reg hp hax he s hM pl v hv c agree hl hu
  hroot (q.giq pl v m.parent.asH c agree hl hu) family ht k.tax k.start k.stop
  info.bound kRA pay (k.back _) (k.front _) small ?_ ?_ scripts⟩
 · intro hf _ hs low
   have hq:1≤(row P).G:=by
    have hy:=(q.cuts hv pl).2.2.2.2.2.1 hax
    rw[m.jet]
    exact(pl.one_le m.parent.size hy.1).trans (le_mul_of_one_le_left
     (hDI m.parent) (by rw[←he];linarith only[τ.slope]))
   have cap:=k.kRl hs (.inl low)
   rw[←hf,eq] at cap
   exact⟨k.low hq (row P).family,cap,k.kRi.plain⟩
 exact fun kRf=>k.normal u.direction kRf
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip ahk.Dual a9c
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}{P:Ideal R}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{ls:List Bin}{p:f8P}{xx:ℕ→ℕ}
variable{a b:Certificate.Interval.gio E}{v:Family}{r:Entry}
open ahk.Geo.Flow ahk.Geo.baE aAy.fE4 ahk.Geo.ahm
open ahk.Geo.ahm.Sea ahk.Geo.ahm.Sea.gcS
variable{F:R}{d:ℕ}{t:Finset K}{H:Raw}
variable{u:I→K}{B V:Polynomial K}{f₀:a5j}{z mode:ℕ}
variable{row:Ideal R→Entry}{ayn:Finset (Ideal R)}{sc:aAy.gil.Score}
theorem kQ9.kRx(k:kQ9 p P r)(v:Family):
  kQ9 p P (hEJ r v):=by
 have m:=k.kRi
 exact⟨k.openRow,⟨m.start,m.stop,m.count,m.af6,m.aDc,m.pay,m.degree,m.height,
  m.other,m.low,m.abu,m.plain⟩,k.side,k.start,k.stop,k.tax,k.bio,k.kRl⟩
theorem Regular.kRu(q:Regular N C i j g w t Δ cut)
  (s:hD7 N G C E L f ls i j)(pick:Ideal R→Family)
  (pk:Agreement g w t h)(lo:1097≤h)(hi:h≤1144)
  (hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)(info:kQ7 p i)
  (good:hD3 p.ag9.law E)(hM:11168834≤M)
  (τ:kRb a b)(he:E=kRw)(hax:hGo P=true)
  (k:kQ9 p P (hFn N C i E Δ cut pick P))
  (c:Chord u g t B V f₀ z w)(agree:∀x∈t,178276≤(marks u (g x)).card)
  (hl:z+1097≤B.natDegree)(hu:B.natDegree+z≤1144)
  (hroot:kRp.kRy (kRp.kRz bpB.b) ≤
   baw.Lift.d3g.d3i B)
  (hc:hFE.dZu p.ag9.law.tax)
  (hprop:8400≤p.ag9.law.phase.proper)(hcurve:157≤p.ag9.law.phase.curve)
  (one:∃s:Script,s.kind=1∧aAy.hEF.fits p.ag9 sc s=true)
  (two:∃s:Script,s.kind=2∧aAy.hEF.fits p.ag9 sc s=true)
  (three:∃s:Script,s.kind=3∧aAy.hEF.fits p.ag9 sc s=true)
  (kRA:kRo P→interval mode (hE5 i N C P))
  (small:kRs p.ag9)(scripts:kRr mode p.ag9 sc):
  ∃v z,hEI a P (hEJ (hFn N C i E Δ cut pick P) v) z ∧
   aAy.gil.gij sc (hEJ (hFn N C i E Δ cut pick P) v) z:=by
 have akE:=q.hGW pick s hp hn k.openRow (k.last info) pk lo hi τ.slope hax
 obtain⟨hv,F,d,pl⟩:=akE.plane
 have cp:=akE.cuts hv pl
 obtain⟨hy,hx⟩:=cp.2.2.2.2.2.1 hax
 have hx₀:bbh F<bb9:=by
  exact_mod_cast (cp.1.trans (mul_le_mul_of_nonneg_left akE.degrees.2.1 (by norm_num))).trans_lt
   (show(4:ℚ)*2920<bb9 by norm_num[bb9])
 have m:=ajs (q.hGt E pick s.hFQ.gap) hp hax pl he
 have cost:=q.kRk s pick hp hn k.openRow
 rcases pl.branch m.parent.prime (pl.xy.trans_lt hx₀) with pr|⟨H,v⟩
 · obtain⟨v,hv,hs⟩:=kRq.proper m hv pl hy hx pr pk (good.arY lo hi)
    (hD9.frame good.2.1).bound hprop hcurve akE.subset akE.cover akE.count
    k.kRi.af6 (k.last info)
   exact⟨v,0,kRq.kRt k τ hn cost hv hs one two three⟩
 let cls:=ahm.family (bbh F) (bbi F) (bbg F)
 let sel:Ideal R→Family:=fun _=>cls
 let rr:=hFn N C i E Δ cut sel
 have fam:(rr P).family=cls:=by simp[rr,hFn,hn,sel]
 have eq:hEJ (hFn N C i E Δ cut pick P) cls=rr P:=by
  simp[hEJ,rr,hFn,hn,sel]
 refine⟨cls,(rr P).G,?_⟩
 rw[eq]
 have k':=k.kRx cls
 rw[eq] at k'
 have a9j:=q.hGW sel s hp hn k'.openRow (k'.last info) pk lo hi τ.slope hax
 exact a9j.kRv (q.hGt E sel s.hFQ.gap) hp hn hax he s.hFy hM pl v hv c
  agree hl hu hroot fam rfl τ cost info k' kRA (q.hHl sel s hp pk lo hi good
   (by omega) info.level hc pl hy) small scripts
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE a9c ahk.Dual
open scoped Classical
variable{g:a5j}{w:K}{t Γ Δ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable{N:Net Ω (Fin 5)}{G C M f k:ℕ}{E:ℚ}{D:Interval.gio E}
variable{L:aeP (value M)}{i j:Bin}{cut:K→Ideal R}{b:f8P}
variable{d8m:List Bin}
theorem Regular.hHc
  (pick:Ideal R→Family)(q:Regular N C i j g w t Δ cut)
  (s:hD7 N G C E L f d8m i j)
  (hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (o:hEH b (hFn N C i E Δ cut pick P))
  (last:(hFn N C i E Δ cut pick P).H≤750 ∧
   (hFn N C i E Δ cut pick P).J≤750)
  (hax:hGo P=false):
  hG9 (fiber Δ (aSG N C i cut) P) P (hFn N C i E Δ cut pick P):=by
 have hb:=((q.hGt E pick s.hFQ.gap).hGm hp hn s.hFy.scale.aaS).2.2
 refine⟨hb,last.1,last.2,?_,o.2.2.1,o.2.2.2,q.hGM pick s hp hn o⟩
 have hJ:=(hGS N C i E Δ cut pick hn).2.2
 simpa only[akY,hax,Bool.false_eq_true,if_false,one_mul,hD6.A] using hJ.le
theorem Regular.hHb
  (pick:Ideal R→Family)(q:Regular N C i j g w t Δ cut)
  (s:hD7 N G C E L f d8m i j)
  (hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (o:hEH b (hFn N C i E Δ cut pick P))
  (last:(hFn N C i E Δ cut pick P).H≤750 ∧
   (hFn N C i E Δ cut pick P).J≤750)
  (pk:gc8 g w t h)(lo:1097≤h)(hi:h≤1144)
  (hax:hGo P=false):
  hG8 g w t (fiber Δ (aSG N C i cut) P) h P
   (hFn N C i E Δ cut pick P) hD6.B:=by
 let y:=hFn N C i E Δ cut pick P
 have reg:=q.hGt E pick s.hFQ.gap
 obtain⟨hg,hf,hb⟩:=reg.hGm hp hn s.hFy.scale.aaS
 have extra:=q.hHc pick s hp hn o last hax
 have par:=(q.hFr hp hn).1
 rw[hax] at par
 obtain⟨hg',hf',_⟩:=hGS N C i E Δ cut pick hn
 simp only[akY,hax,Bool.false_eq_true,if_false,one_mul] at hg' hf'
 have hH:0≤y.H:=(div_nonneg hg (by norm_num)).trans hf
 have hJ:0≤y.J:=(div_nonneg hg (by norm_num)).trans hb
 have hj:ggq P≤4*(4000000/88024)*(1200-y.G/2):=
  extra.second.trans (mul_le_mul_of_nonneg_left
   (sub_le_sub (extra.lastJ.trans (show(750:ℚ)≤1200 by norm_num)) le_rfl) (by norm_num))
 have ad3:y.N*f8Q.scale+586300000000*y.H≤(fiber Δ (aSG N C i cut) P).card:=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num) hJ)).trans extra.aK5
 refine⟨⟨par,q.hGZ,fun z hz=>q.sub (hGb.mp hz).1,pk,?_,hg',hf'.le,?_,hf,
  last.1.trans (by norm_num),reg.afs P hp,?_⟩,lo,hi,hj,ad3⟩
 · exact(add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) hH)).trans ad3
 · exact hj.trans ((mul_le_mul_of_nonneg_left
    (sub_le_self _ (div_nonneg hg (by norm_num))) (by norm_num)).trans (by norm_num))
 · have hu:(bpB.b:ℚ)≤343392:=by exact_mod_cast bpB.range.2
   unfold hD6.B
   linarith only[hu]
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip ahk.Dual a9c
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}{P:Ideal R}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{ls:List Bin}{p:f8P}{xx:ℕ→ℕ}
variable{a b:Certificate.Interval.gio E}{v:Family}{r:Entry}
open baw.avW.Mixed.dQE.kRE
open ahk.Geo.ahm ahk.Geo.ahm.Sea.gcS a9c.aAy
open ahk.Certificate.aOL.bpD (khO)
variable{t:Finset K}{u:I→K}{B V:Polynomial K}{f₀:a5j}{z mode:ℕ}
variable{sc:gil.Score}{m:a9c.avX}
variable{O:khO}{dQN:bpA}{rows:aeP (value 11168834)}
def kSi(i:Bin)(m:a9c.avX):f8P:=⟨m,i.stop,[]⟩
structure kR0(i:Bin) (m:a9c.avX):Prop where
 info:kQ7 (kSi i m) i
 good:hD3 m.law kSa.E
 checked12:kRC.aEg bpB.b m.law
 checkedUpper:kRF.aEg bpB.b m.law
 edge:hFE.dZu m.law.tax
 prop:8400≤ m.law.phase.proper
 curve:157≤ m.law.phase.curve
 small:fE4.kRs m
def kSc(i:Bin)(m:a9c.avX):Bool:=
 decide (m.law.hi=i.hi∧900000< i.stop∧i.stop≤ m.tick m.n∧m.tick 0≤215000 ∧
  0< m.law.tax.C∧m.tick m.n≤5250000∧(m.row m.n).C≤75000000000) &&
 ahk.Certificate.hJ8 (m.n+1) (fun j=>decide (2*(m.row j).C≤(m.row j).g)) &&
 decide (hD3 m.law kSa.E) && decide (kRC.aEg bpB.b m.law) &&
 decide (kRF.aEg bpB.b m.law) &&
 decide (8400≤ m.law.phase.proper∧157≤ m.law.phase.curve) &&
 hEF.small m
theorem kR0.checked(h:kSc i m=true)(edge:hFE.dZu m.law.tax):
  kR0 i m:=by
 simp only[kSc,Bool.and_eq_true,decide_eq_true_eq,ahk.Certificate.hJ9] at h
 obtain⟨⟨⟨⟨⟨⟨⟨a,b,c,d,e,f,g⟩,s⟩,u⟩,v⟩,w⟩,x,y⟩,z⟩:=h
 exact⟨⟨rfl,a,b,c,d,e,f,g,fun j hj=>s j (Nat.lt_succ_of_le hj)⟩,
  u,v,w,edge,x,y,hEF.kRl z⟩
structure kRB(i:Bin) (m:a9c.avX) (mode:ℕ) (sc:gil.Score):Prop where
 aA8:10000000000000000≤ sc (hEF.aA8 m i.stop) (fun _=>0)
 one:∃s:Script,s.kind=1∧hEF.fits m sc s=true
 two:∃s:Script,s.kind=2∧hEF.fits m sc s=true
 three:∃s:Script,s.kind=3∧hEF.fits m sc s=true
 scripts:fE4.kRr mode m sc
 gWy:gil.kRD (gil.kRG bpB.b) m sc
 twelve:∃s,kRC.kSb m sc s
 thirteen:∃s,kRF.kSb m sc 13 s
 fourteen:∃s,kRF.kRH m sc 14 s 100000000=true
theorem kSg:kSa.E=fE4.kRw:=by
 rcases iρ with ⟨i⟩
 fin_cases i<;>rfl
theorem kR0.bpa(a:kR0 i m)
  (st:bpC O dQN i m)(dr:kRB i m mode sc)
  (q:Regular N C i j g w t Δ cut)
  (s:hD7 N G C kSa.E rows f ls i j)
  (pk:Agreement g w t h)(lo:1097≤h)(hi:h≤1144)
  (total:264940000000000000=t.card)
  (c:Chord u g t B V f₀ z w)(agree:∀x∈t,178276≤(marks u (g x)).card)
  (hl:z+1097≤B.natDegree)(hu:B.natDegree+z≤1144)
  (hroot:kRp.kRy (kRp.kRz bpB.b) ≤
   baw.Lift.d3g.d3i B)
  (hp:P∈hFt N C i Δ cut)
  (kRA:kRo P→fE4.interval mode (hE5 i N C P)):
  ∃(v:Family) (z:ℚ),
   let e:=hEJ (hFn N C i kSa.E Δ cut (fun _=> .base) P) v
   hEI kSa.asH P e z∧gil.gij sc e z:=by
 let pick:Ideal R→Family:=fun _=> .base
 let p:=kSi i m
 let r:=hFn N C i kSa.E Δ cut pick P
 have info:=a.info
 by_cases hrow:hEH p r
 · have hn:P≠ ⊥ := by
    intro e
    have ht:hE5 i N C P<val i.stop:=hrow.2.1
    rw[hE5,if_pos e] at ht
    exact(lt_irrefl _) ht
   have hx:=kSe s.hFy s.hFQ st.hE4
   have k:=q.kRh pk pk lo hi total s kSa.aFk
    (st.kSh s.hFQ.valid) hx a.good (by decide) info pick hp hn hrow
   cases he:hGo P with
   | true=>
    exact q.kRu s pick pk lo hi hp hn info a.good le_rfl kSa.aFk
     kSg he k c agree hl hu hroot a.edge a.prop a.curve dr.one dr.two dr.three
     kRA a.small dr.scripts
   | false=>
    have last:=k.last info
    exact q.kSf s pick pk lo hi hp hn info a.good (by decide) kSa.aFk
     total he k (q.hHb pick s hp hn hrow last pk lo hi he)
     (q.hHc pick s hp hn hrow last he) (gil.kSd a.good.2.2.2.1)
     a.checked12 a.checkedUpper dr.gWy dr.twelve dr.thirteen dr.fourteen
 exact⟨.base,0,q.hEK pick s total info.stop info.level hp pk lo hi a.good (by decide)
  ⟨info.hLi,info.cover,info.start,info.tax⟩ dr.aA8 dr.one dr.two hrow⟩
end ahk.Certificate.a9e.Section
end
end
end
