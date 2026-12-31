import ProximityPrize.SubmissionLower.TiltRank7113
import ProximityPrize.SubmissionLower.BevelGridTwo
import ProximityPrize.SubmissionLower.FourthMotion107
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Bevel.Tilt
open Finset Aster71.Swell
variable{a b c d e g h i j k l m n p q r s t u v w x y z R B G Z₀:ℕ}
set_option maxHeartbeats 9000000
def reach3(z h s:ℕ):=min (last3 z h s+1) (s+1-h)
def times2(h s l r:ℤ):=
 2*(h+1)*r+r*(r-1)+2*(s+1)*(l+1-r)-2*l*(l+1)

theorem multiplicity2(z h s:ℕ):
  2*(multiplicity z h s:ℤ)=times2 h s (last3 z h s) (reach3 z h s):=by
 let l:=last3 z h s
 let r:=min (l+1) (s+1-h)
 let v (j:ℕ):=last2 h s j+1
 let m:= ∑j∈range (l+1),v j
 have hr:r≤l+1:=min_le_left ..
 have piece (j:ℕ) (hj:j∈range (l+1)):
   v j+2*j+(if j<r then s+1 else 0)=s+1+(if j<r then h+1+j else 0):=by
  rw[mem_range] at hj
  unfold v last2 r l last3 at *
  split<;>omega
 have e:=sum_congr (s₁:=range (l+1)) rfl piece
 have filt:(range (l+1)).filter (· < r)=range r:=by
  ext j
  simp only[mem_filter,mem_range]
  omega
 rw[sum_add_distrib,sum_add_distrib,←sum_filter,filt,sum_add_distrib (f:=fun _=>s+1),←sum_filter,filt,
  sum_add_distrib (f:=fun _=>h+1),←mul_sum,sum_const,sum_const,sum_const,card_range,card_range] at e
 simp only[nsmul_eq_mul] at e
 have p:=sum_range_id_mul_two (l+1)
 rw[Nat.add_sub_cancel] at p
 have q:=sum_range_id_mul_two r
 have bal:2*(h+1)*r+r*(r-1)+2*(s+1)*(l+1-r)=2*l*(l+1)+2*m:=by
  have y:=Nat.sub_add_cancel hr
  have w:=congrArg (fun x=>(s+1)*x) y
  unfold m
  zify at e p q w ⊢
  linear_combination -2*e+2*p-q+2*w

 rw[←coefficient]
 change 2*(m:ℤ)=times2 h s l r
 have v₀:r*(r-1)+r=r*r:=by
  cases r with
  | zero=>simp
  | succ r=>simp only[Nat.succ_sub_one];ring
 have e₀:(↑(r*(r-1)):ℤ)=(r:ℤ)*(r-1):=by
  have e₁:=congrArg (Nat.cast:ℕ→ℤ) v₀
  rw[Nat.cast_add,Nat.cast_mul r r] at e₁
  linear_combination e₁
 have h₀:=congrArg (Nat.cast:ℕ→ℤ) bal
 rw[Nat.cast_add,Nat.cast_add,e₀] at h₀
 push_cast [Nat.cast_sub hr] at h₀
 unfold times2
 linear_combination -h₀

theorem divisors(n:ℕ):
  2*(n*(n+1)/2)=n*(n+1)∧6*(n*(n+1)*(n+2)/6)=n*(n+1)*(n+2):=by
 suffices h:∃x y,n*(n+1)=2*x∧n*(n+1)*(n+2)=6*y by
  obtain⟨x,y,hx,hy⟩:=h
  omega
 induction n with
 | zero=>exact⟨0,0,rfl,rfl⟩
 | succ n ih=>
  obtain⟨x,y,hx,hy⟩:=ih
  refine⟨x+n+1,y+x+n+1,?_,?_⟩
  · linear_combination hx
  · linear_combination hy+3*hx

def times6(s g c d h e:ℤ):=
 6*(s+1)*(c+d*g+h*g)+3*d*(s*(s+1))+e*(s*(s+1)*(s+2))

theorem prices6(s g c d h e:ℕ):
  6*(↑((s+1)*(c+d*g+h*g)+d*(s*(s+1)/2)+e*(s*(s+1)*(s+2)/6)):ℤ) =
   times6 s g c d h e:=by
 obtain⟨f,g'⟩:=divisors s
 zify at f g'
 push_cast
 unfold times6
 linear_combination 3*(d:ℤ)*f+(e:ℤ)*g'

namespace Four
def token(a w z p R c d h e g:ℕ):=12*(valueAt a w z p R c d h e g:ℤ)
theorem token_eq(a w z p R c d h e g:ℕ):
  let x:=min g p
  let y:=min R (w-g)
  token a w z p R c d h e g =
   times2 x y (last3 z x y) (reach3 z x y)*times6 (a-g:ℕ) g c d h e:=by
 dsimp only[token,valueAt]
 rw[←multiplicity2,←prices6,Nat.cast_mul]
 ring

theorem token_fits{f:ℕ→ℕ}
  (hg:LinearOn n f)(hs:LinearOn n (fun k=>a-f k))
  (hx:LinearOn n (fun k=>min (f k) p))
  (hy:LinearOn n (fun k=>min R (w-f k)))
  (hl:LinearOn n (fun k=>last3 z (min (f k) p) (min R (w-f k))))
  (hr:LinearOn n (fun k=>reach3 z (min (f k) p) (min R (w-f k))))
  (c d h e:ℕ):SeriesFit n 5 (fun k=>token a w z p R c d h e (f k)):=by
 have fx:=hx.fits
 have fy:=hy.fits
 have L:=hl.fits
 have V:=hr.fits
 have S:=hs.fits
 have F:=hg.fits
 have A:=((((fixed 2).mul (fx.add (fixed 1))).mul V).add (V.mul (V.sub (fixed 1)))).add
  (((fixed 2).mul (fy.add (fixed 1))).mul ((L.add (fixed 1)).sub V))
 have A':=A.sub (((fixed 2).mul L).mul (L.add (fixed 1)))
 have T:=S.add (fixed 1)
 have B:=(((fixed 6).mul T).mul (((fixed c).add ((fixed d).mul F)).add ((fixed h).mul F))).add
  (((fixed 3).mul (fixed d)).mul (S.mul T))
 have B':=B.add ((fixed e).mul ((S.mul T).mul (S.add (fixed 2))))
 refine(A'.mul B').congr fun k _=> ?_
 exact token_eq ..

def Regular(a w z p R:ℕ):=w≤a∧R=2*z∧z≤p∧p≤R∧2*R≤w

def strips(w z p R i j:ℕ):=
 j≤z∨(z≤ i∧j≤p)∨(p≤ i∧j≤w-R) ∨
  (w-R≤ i∧j≤w+1-p)∨w+1-p≤ i

theorem strip(h₀:Regular a w z p R)(h₁:strips w z p R i j)(h₂:j≤w+1)
  (c d h e:ℕ):
  fifthPanel (token a w z p R c d h e) i j =
   720*∑t∈Ico i j,token a w z p R c d h e t:=by
 apply fifthPanel_eq
 intro r hr
 have reach (k:ℕ) (hk:k<many (j-i) 2 r):i+r+2*k<j:=by
  have:=(within (by decide:0<2) hr).mp hk
  omega
 rcases h₀ with ⟨ha,hR,hp,hp',hw⟩
 refine token_fits ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _
 · exact⟨↑(i+r),2,fun k _=>by dsimp only;omega⟩
 · refine⟨↑(a-(i+r)),-2,fun k hk=> ?_⟩
   have:=reach k hk
   dsimp only
   omega
 · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
   · refine⟨↑(min (i+r) p),2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min (i+r) p),2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min (i+r) p),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min (i+r) p),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min (i+r) p),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
 · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
   · refine⟨↑(min R (w-(i+r))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min R (w-(i+r))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min R (w-(i+r))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min R (w-(i+r))),-2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(min R (w-(i+r))),-2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
 · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
 · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega
   · refine⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only[reach3,last3]
     omega

def rapidFull(a w z p R c d h e:ℕ):=
 let f:=token a w z p R c d h e
 (fifthPanel f 0 z+fifthPanel f z p+fifthPanel f p (w-R) +
  fifthPanel f (w-R) (w+1-p)+fifthPanel f (w+1-p) (w+1)).toNat/8640

theorem rapidFull_eq(h₀:Regular a w z p R)(c d h e:ℕ):
  rapidFull a w z p R c d h e=full a w z p R c d h e:=by
 obtain⟨ha,hR,hp,hp',hw⟩:=h₀
 have hs:=fun {i j} (hx:strips w z p R i j) (hy:j≤w+1)=>
  strip (show Regular a w z p R from ⟨ha,hR,hp,hp',hw⟩) hx hy c d h e
 dsimp only[rapidFull]
 rw[hs (i:=0) (j:=z) (Or.inl le_rfl) (by omega),
  hs (i:=z) (j:=p) (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)) (by omega),
  hs (i:=p) (j:=w-R) (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩))) (by omega),
  hs (i:=w-R) (j:=w+1-p) (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)))) (by omega),
  hs (i:=w+1-p) (j:=w+1) (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))) le_rfl]
 repeat rw[←mul_add,sum_Ico_consecutive _ (by omega) (by omega)]
 rw[←range_eq_Ico,full,rectangle_eq]
 simp only[token,←mul_sum,←Nat.cast_sum]
 omega

end Four

def slabAt(m G B Z₀ j:ℕ):=
 slab36 m (G+j:ℕ) (B-j:ℕ) (min ((B-j)/2) (Z₀-j)+1:ℕ)
theorem slabFits{f:ℕ→ℕ}(hd:LinearOn n (fun k=>G+f k))
  (hx:LinearOn n (fun k=>B-f k))
  (hn:LinearOn n (fun k=>min ((B-f k)/2) (Z₀-f k)+1))(m:ℕ):
  SeriesFit n 5 (fun k=>slabAt m G B Z₀ (f k)):=by
 have D:=hd.fits
 have fx:=hx.fits
 have N:=hn.fits
 have M:=fixed (n:=n) m
 have A:=((((fixed 3).mul M).mul (M.add (fixed 1))).add
  ((fixed 6).mul (D.sq.sub (M.mul D)))).add ((((fixed 3).mul (D.sub M)).mul fx))
 have A':=A.add (fx.mul (((fixed 2).mul fx).add (fixed 1)))
 have W:=N.sub (fixed 1)
 have J:=fx.add (fixed 1)
 have U:=((fixed 6).mul J).mul A'
 have V:=((fixed 3).mul (((fixed 2).mul A').add
  (J.mul (((fixed 5).mul fx).add (fixed 2))))).mul W
 have H:=((((fixed 18).mul fx).add (fixed 12)).mul W).mul (((fixed 2).mul N).sub (fixed 1))
 have P:=((fixed 24).mul N).mul W.sq
 obtain⟨q,hq,eq⟩:=N.mul (((U.sub V).add H).sub P)
 exact⟨q,hq.trans (by decide),eq⟩

theorem slab_panel(hh:j≤ min B Z₀+1)
  (hc:j≤2*Z₀+2-B∨2*Z₀+2-B≤ i)(m G:ℕ):
  fifthPanel (slabAt m G B Z₀) i j =
   720*∑t∈Ico i j,slabAt m G B Z₀ t:=by
 apply fifthPanel_eq
 intro r hr
 have reach (k:ℕ) (hk:k<many (j-i) 2 r):i+r+2*k<j:=by
  have:=(within (by decide:0<2) hr).mp hk
  omega
 refine slabFits ?_ ?_ ?_ _
 · exact⟨↑(G+(i+r)),2,fun k _=>by dsimp only;omega⟩
 · refine⟨↑(B-(i+r)),-2,fun k hk=> ?_⟩
   have:=reach k hk
   dsimp only
   omega
 · rcases hc with hc|hc
   · refine⟨↑((B-(i+r))/2+1),-1,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only
     omega
   · refine⟨↑(Z₀-(i+r)+1),-2,fun k hk=> ?_⟩
     have:=reach k hk
     dsimp only
     omega

def quick36(w z p R m:ℕ):=
 let B:=w+z-(2*R+2)
 let Z₀:=p+z-(R+1)
 let n:=min B Z₀+1
 let l:=min n (2*Z₀+2-B)
 let f:=slabAt m (R+1-z) B Z₀
 (fifthPanel f 0 l+fifthPanel f l n)/720

theorem totalSum(m G B Z₀ n:ℕ):
  total36 m G B Z₀ n= ∑j∈range n,slabAt m G B Z₀ j:=by
 induction n with
 | zero=>simp[total36]
 | succ n ih=>rw[total36,ih,sum_range_succ];rfl

theorem quick36_eq(w z p R m:ℕ):quick36 w z p R m=packed36 w z p R m:=by
 let B:=w+z-(2*R+2)
 let Z₀:=p+z-(R+1)
 let n:=min B Z₀+1
 let l:=min n (2*Z₀+2-B)
 let f:=slabAt m (R+1-z) B Z₀
 change (fifthPanel f 0 l+fifthPanel f l n)/720=total36 m (R+1-z) B Z₀ n
 have h:l≤n:=min_le_left ..
 rw[slab_panel (i:=0) (j:=l) (B:=B) (Z₀:=Z₀) h (Or.inl (min_le_right ..)),
  slab_panel (i:=l) (j:=n) (B:=B) (Z₀:=Z₀) le_rfl (by unfold l;omega),←mul_add,
  sum_Ico_consecutive _ (by omega) h,←range_eq_Ico,totalSum]
 omega

end Aster71.Bevel.Tilt
end
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel.Tilt.Four
variable{χ:Vault}{ξ:ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{J₀ J₁:ℕ}
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ J₀ L₀ t₀ r₀ J₁ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
section
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
structure Sliding(χ:Vault) (ξ b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L h:ℕ):Prop where
 limit:5*ξ≤e
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 fourth:J₁≤J₀
 sloped:L₁≤L₀

 localFee:∀j≤b+u, ∃A U θ,a≤A∧L₀≤U∧payAt m e ξ j≤θ∧θ≤ m ∧
  (∃n,m≤n∧DoubleCut.BalancedC (A-b) (w-u) (z-t₀) (q₀-r₀) n) ∧
  bill A w z q₀ J₀ U θ+χ.wage*Vault.work χ.order j≤δ+χ.refund +
   bill (A-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (U-L₁) (θ-j)

variable[Fintype ι]{δ L Ht:ℕ}
theorem reserve_sliding[CharP k 2130706433](h:Sliding χ ξ H.totalDegree (Raw.index H) a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L Ht)
  (bal:χ.paid μ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ J₀ L₀ d n≤262144*δ+finrank k (reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ J₀ L₀ d n):=by
 have fee:=h.localFee
 choose A U θ ha hu hθ ht₀ hhigh hfee using fun i=>fee (μ i) (contact_bound hH (hp i).divides)
 let f (i:ι):=modTestC H (pin i) (msg i) (A i-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (U i-L₁) (θ i)
 let T (i:ι):=Image (pin i) (θ i) ⧸ shadowC H (pin i) (msg i)
  (A i-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (U i-L₁) (θ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=stock k a w z q₀ J₀ L₀ d n)
  (W:=reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ J₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,dvd_trans (pow_dvd_pow _ (hθ i)) hg⟩)
 rw[stock_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 have hf (i:ι):finrank k ((stock k a w z q₀ J₀ L₀ d n).map (f i)) +
   χ.wage*Vault.work χ.order (μ i)≤δ+χ.refund:=by
  obtain⟨u,hcap,hb⟩:=hhigh i
  have hv:=payAt_le h.limit m (μ i)
  have hcut:stock k a w z q₀ J₀ L₀ d n≤frame k (A i) w z q₀ J₀ (U i):=by
   intro F hF
   obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=joint_box.mp (stock_le hF)
   exact joint_box.mpr ⟨h₁.trans (ha i),h₂,h₃,h₄,h₅,h₆.trans (hu i)⟩
  have hh':=modTest_boundC (H:=H) hh
   (h.size.trans (ha i)) h.width h.cap h.joint h.fourth (h.sloped.trans (hu i)) (hp i) hb (show θ i-μ i≤u by have:=ht₀ i;omega)
   (stock k a w z q₀ J₀ L₀ d n) hcut
  have hl:=hfee i
  unfold f
  omega
 have hsum:=sum_le_sum (s:=univ) (fun i _=>hf i)
 rw[sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
 unfold Vault.paid at bal
 have bound:=bal
 exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)

end
section
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
section
variable[Fintype ι][CharP k 2130706433]
theorem archive_sliding(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hl:a≤l)(hs₀:a≤L₀)(hs₁:a-H.totalDegree≤L₀-L₁)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ J₁ L₁)
  (hp:∀P∈shelf k l a w z q₀ J₀ L₀,π P∈shelf k l a w z q₀ J₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:Sliding χ ξ H.totalDegree (Raw.index H) a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
  (bal:χ.paid μ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
   creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (store pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lowerC a w z q₀ J₀ L₀ (131071+h) (n+h*a)
 have h₂:=residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) h
 have h₃:=exact_rank (J₀:=J₀) hD (show a≤a from le_rfl) hl hs₀ w z q₀
 have h₄:=exact_rank (J₀:=J₀-J₁) hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
 have h₅:=reserve_sliding hM bal ht hh hf hc (131071+h) (n+h*a)
 have h₆:=store_rank hh hD hM.size hM.width hM.cap hM.joint hM.fourth hM.sloped ht hp pin msg (fun i=>payAt m e ξ (μ i))
  (131071+h) (n+h*a)
 exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ J₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (degree a w z q₀ J₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) (depth a w z q₀ J₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))
  (poles a w z q₀ J₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg

end
section
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
structure Flexible(χ:Vault) (ξ b u L h l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ c:ℕ):Prop where
 meter:Sliding χ ξ b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ m e δ L h
 labels:a≤l
 root:a≤L₀
 rest:a-b≤L₀-L₁
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (limitAt (131071+h) L m e) h δ c <
  creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u (limitAt (131071+h) L m e) L h

variable[Fintype ι][CharP k 2130706433]

local notation "AB" => FourthMotion.FrameBounds.mk a w z q₀ J₀

theorem interpolateSliding(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H=2)(hQ:topPair H=r₀)(hjt:topTag H=J₁)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈shelf k l a w z q₀ J₀ L₀,π P∈shelf k l a w z q₀ J₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ J₀ L₀ 2 r₀ J₁ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   FourthMotion.increment AB (FourthMotion.FrameBounds.residual AB (toE H)) Banner.scale
    (weightedTotalDegree Banner.scale (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈FourthMotion.roof φ l AB Banner.scale (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤2∧topPair H≤r₀∧topTag H≤J₁∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hjt.le,hS⟩)
 have h₁:=archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hf₀:FourthMotion.FrameBounds.allows AB (toE H):=by
  unfold FourthMotion.FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,DoubleCut.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hZ,hQ,hjt]
  exact⟨hM.meter.size,hM.meter.width,hM.meter.cap,hM.meter.joint,hM.meter.fourth⟩
 have hr (t:ℕ):=FourthMotion.roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=Banner.scale)
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hjt hs store_le
  (FourthMotion.roof_start φ l AB Banner.scale) (FourthMotion.roof_mono φ l AB Banner.scale)
  (fun _=>FourthMotion.roof_finite) (fun t _=>hr t)
  (fun P hP=>FourthMotion.into_roof φ (palette_mono le_rfl stock_le (store_le hP))) ht h₁
 refine⟨t,hw,y,?_,hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩

end
end
end Aster71.Bevel.Tilt.Four
end
