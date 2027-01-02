import ProximityPrize.SubmissionLower.PageRush18
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
set_option autoImplicit false
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.Geo.ahm.ahl.vgh
open ahk.nTd
/-- This page fixes just the two coefficients used by stampTest. -/
def page(M:ℕ):Page:=⟨0,0,0,0,0,M,1336,0,0,0,0,0,0,0⟩
def gate(K M h T:ℕ):Bool:=
 Nat.blt (Nat.add (Nat.mul K 8900) (Nat.mul (Nat.mul (Nat.add T 1) h) 1000))
  (Nat.mul (Nat.mul (Nat.mul M h) h) 1000)
def aNg(D h x:ℕ):Bool:=
 Nat.ble (Nat.mul (Nat.mul 58609375 D) (Nat.mul x (Nat.sub 2048 x)))
  (Nat.mul 102075361035747328 h)
def bdZ(M h T:ℕ):ℕ:=
 Nat.mul (Nat.mul 5368709120 h) (Nat.sub (Nat.mul M h) (Nat.mul 3 (Nat.add T 1)))
def cubic(x:ℕ):ℕ:=
 Nat.mul x (Nat.add 24641536 (Nat.mul x (Nat.add 16384 (Nat.mul 5 x))))
private theorem aa5{a b q:ℕ}(h:a≤q*b):Page.kcV a b≤q:=by
 unfold Page.kcV
 by_cases hb:b=0
 · simp[hb]
 apply Nat.lt_succ_iff.mp
 rw[Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul]
 omega
private theorem quota_ok{D h x l:ℕ}(hx:l+x=1024)(hq:aNg D h x=true):
  Page.kcV ((10002+bee 1336)*1000*D*(1024^2-l^2)*10000)
   (129*2130706433*h*1024^2)≤680:=by
 have he:1024^2-l^2=x*(2048-x):=by
  rw[show 2048-x=1024+l by omega]
  apply Nat.sub_eq_of_eq_add
  nlinarith [congrArg (fun a:ℕ=>a*l) hx,congrArg (fun a:ℕ=>a*x) hx]
 rw[he,show bee 1336=1251 by decide]
 change Nat.ble _ _=true at hq
 rw[Nat.ble_eq] at hq
 change 58609375*D*(x*(2048-x))≤102075361035747328*h at hq
 apply aa5
 linarith only[hq]
theorem positive{M D T h x:ℕ}(hD:D<2130706433)
  (hx:x<1024)(hq:aNg D h x=true)(hc:D*T*cubic x<bdZ M h T):
  (page M).kgt D T h (1024-x)=true:=by
 let l:=1024-x
 have hl:l+x=1024:=Nat.sub_add_cancel hx.le
 have ht:=quota_ok hl hq
 change (page M).kgt D T h l=true
 simp only[Page.kgt,page,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
 refine⟨⟨⟨hD,by omega⟩,by omega⟩,Or.inl ⟨ht,by omega,?_⟩⟩
 have he:24641536+x*(16384+5*x)+26624*l=46661632+5*l*l:=by
  nlinarith [congrArg (fun a:ℕ=>a*l) hl,congrArg (fun a:ℕ=>a*x) hl]
 change D*T*(x*(24641536+x*(16384+5*x))) <
  5368709120*h*(M*h-3*(T+1)) at hc
 rw[Nat.mul_sub,Nat.lt_sub_iff_add_lt] at hc
 rw[show 1024-l=x by omega]
 linarith only[hc,congrArg (fun n:ℕ=>D*T*x*n) he]
theorem zero{M D T h:ℕ}(hD:D<2130706433)
  (hq:aNg D h 1024=true)(hc:gate (D*T) M h T=true):
  (page M).kgt D T h 0=true:=by
 have ht:=quota_ok (by decide:0+1024=1024) hq
 have small (q:ℕ) (hs:q≤680):
   max 8900 (Page.kcV (10000*(4000*10000+4001*(10000-q))) ((10000-q)^2))=8900:=by
  apply max_eq_left
  apply aa5
  have hl:9320≤10000-q:=by omega
  nlinarith [Nat.mul_le_mul_left (10000-q) hl]
 simp only[Page.kgt,page,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
 refine⟨⟨⟨hD,by decide⟩,by omega⟩,Or.inr (Or.inl ?_)⟩
 rw[small _ ht]
 unfold gate at hc
 rw[Nat.blt_eq] at hc
 change D*T*8900+(T+1)*h*1000<M*h*h*1000 at hc
 norm_num
 linarith only[hc]
end ahk.Geo.ahm.ahl.vgh
end
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.Geo.ahm.ahl.vgh
open ahk.nTd
/- This search is untrusted. The chosen complement x is checked by
   quota and cubic before it can contribute any charge. -/
private def stepX(K G x:ℕ):ℕ:=
 Nat.div
  (Nat.add (Nat.sub G 1)
   (Nat.mul (Nat.mul K (Nat.mul x x)) (Nat.add 16384 (Nat.mul 10 x))))
  (Nat.mul K (Nat.add 24641536 (Nat.mul x (Nat.add 32768 (Nat.mul 15 x)))))
private def guessX(K G n p q:ℕ):ℕ:=
 if Nat.blt n 142 then stepX K G (Nat.sub (Nat.mul 2 q) p)
 else
  force (if n=143 then stepX K G (stepX K G 1024) else q) fun r=>
  force (stepX K G r) fun s=>stepX K G s
private def correctX(K G x:ℕ):ℕ:=
 if Nat.blt (Nat.mul K (cubic x)) G then x
 else if Nat.blt (Nat.mul K (cubic (Nat.sub x 1))) G then Nat.sub x 1 else 1024
private theorem correctX_ok{K G x:ℕ}(h:correctX K G x<1024):
  K*cubic (correctX K G x)<G:=by
 unfold correctX at *
 split at h
 · next h'=>rw[if_pos h'];exact Nat.blt_eq.mp h'
 · next h'=>
    rw[if_neg h']
    split at h
    · next hh=>rw[if_pos hh];exact Nat.blt_eq.mp hh
    · omega
def angle(M D T h l:ℕ):ℕ:=
 if (page M).kgt D T h l then
  if l=0 then 0 else D*T*l*l+(T+1)*1024^2
 else Page.aPM
def model(M D T s:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>Page.aPM
 | n+1,h,z,p=>
  if z=1 then angle M D T h 0 else
  s*angle M D T h (z%2048)+model M D T s n (h+s) (Page.advance z p) (z%2048)
def search(D T K M s:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ
 | 0,_,_,_=>Page.aPM
 | n+1,h,p,q=>
  if gate K M h T then if aNg D h 1024 then 0 else Page.aPM
  else
   force (bdZ M h T) fun G=>
   force (correctX K G (guessX K G n p q)) fun x=>
   if Nat.blt x 1024 && aNg D h x then
    let l:=Nat.sub 1024 x
    Nat.add (Nat.mul s (Nat.add (Nat.mul K (Nat.mul l l)) (Nat.mul (Nat.add T 1) 1048576)))
     (force (Nat.add h s) fun r=>search D T K M s n r q x)
   else Page.aPM
private theorem link{l y:ℕ}(hl:l≤1024)(hy:0<y)(aE7:ℕ):
  ∃z,1<z∧z%2048=l∧Page.advance z aE7=y:=by
 by_cases hp:aE7=0
 · refine⟨l+2048*y,by omega,by omega,?_⟩
   unfold Page.advance
   rw[show(l+2048*y)/2048=y by omega]
   simp[hp]<;>omega
 · refine⟨l+2048*(32*y+31),by omega,by omega,?_⟩
   unfold Page.advance
   rw[show(l+2048*(32*y+31))/2048=32*y+31 by omega]
   simp only[hp,if_false]
   split_ifs<;>omega
private theorem stop{M D T s n h:ℕ}(aE7:ℕ):
  ∃z,0<z∧model M D T s (n+1) h z aE7≤Page.aPM:=by
 refine⟨1,by decide,?_⟩
 simp only[model,if_true,angle]
 split<;>simp
theorem model_bound{M D T s n h p q:ℕ}(hD:D<2130706433)(aE7:ℕ):
  ∃z,0<z∧model M D T s n h z aE7≤ search D T (D*T) M s n h p q:=by
 induction n generalizing h p q aE7 with
 | zero=>exact⟨1,by decide,le_rfl⟩
 | succ n ih=>
  simp only[search,nTf]
  split
  · next hg=>
     split
     · next hq=>
        refine⟨1,by decide,?_⟩
        simp only[model,if_true,angle,zero hD hq hg,le_refl]
     · exact stop aE7
  · let x:=correctX (D*T) (bdZ M h T) (guessX (D*T) (bdZ M h T) n p q)
    split
    · next ok=>
       rw[Bool.and_eq_true,Nat.blt_eq] at ok
       have hx:x<1024:=ok.1
       have hv:=positive hD hx ok.2 (correctX_ok hx)
       obtain⟨t,ht,ht'⟩:=ih (h:=h+s) (p:=q) (q:=x) (1024-x)
       obtain⟨z,hz,hz',hz''⟩:=link (show 1024-x≤1024 by omega) ht aE7
       refine⟨z,by omega,?_⟩
       rw[model,if_neg (by omega:z≠1),hz',hz'',angle,if_pos hv,if_neg (by omega:1024-x≠0)]
       apply Nat.add_le_add _ ht'
       change s*(D*T*(1024-x)*(1024-x)+(T+1)*1024^2) ≤
        s*(D*T*((1024-x)*(1024-x))+(T+1)*1048576)
       rw[Nat.mul_assoc (D*T)]
       exact le_rfl
    · exact stop aE7
end ahk.Geo.ahm.ahl.vgh
end
