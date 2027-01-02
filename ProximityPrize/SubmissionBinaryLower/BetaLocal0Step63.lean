import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false

section LocalBCertL063
namespace ep8
section Core
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
def SH:Nat:= 80
def B80:Nat:= 1 <<< SH
def M80:Nat:= B80 - 1
lemma bAy:B80= 2 ^ SH:= by
  simp[B80,Nat.shiftLeft_eq]
lemma cdw:0 < B80:= by
  rw[bAy];exact Nat.pow_pos oQ
lemma epT (x:Nat):x >>> SH= x / B80:= by
  rw[Nat.shiftRight_eq_div_pow,bAy]
lemma eot (x:Nat):x &&& M80= x % B80:= by
  have h:M80= 2 ^ SH - 1:= by simp[M80,bAy]
  rw[h,bAy,Nat.and_two_pow_sub_one_eq_mod]
structure KH where
  p:Nat
  n:Nat
  r:Nat
inductive ak0 (B:Nat):(Nat->Nat)->Nat->Nat->Prop where
  | done {m:Nat}:ak0 B (fun _=> 0) 0 m
  | step {f:Nat->Nat} {v m:Nat} (c:Nat):
      ak0 B f v m->c ≤ m →
      ak0 B (fun j=> match j with | 0=> c | j + 1=> f j) (c + B * v) m
lemma ak0.weaken {B:Nat} {f:Nat->Nat} {v a b:Nat}
    (e:ak0 B f v a) (d:a ≤ b):ak0 B f v b:= by
  induction e with
  | done=> exact .done
  | step c _ hc ih=> exact .step c (ih d) (Nat.le_trans hc d)
lemma ak0.add {B:Nat} {d a:Nat->Nat} {g c f b:Nat}
    (h:ak0 B d g f) (e:ak0 B a c b):
    ak0 B (fun j=> d j + a j) (g + c) (f + b):= by
  induction h generalizing a c b with
  | done=> simpa [Nat.zero_add] using e.weaken (Nat.le_add_left _ _)
  | @step f₁' v₁' m₁' c₁ hf₁ hc₁ ih=>
    cases e with
    | done=> simpa [Nat.add_zero] using (ak0.step c₁ hf₁ hc₁).weaken (Nat.le_add_right _ _)
    | @step f₂' v₂' m₂' c₂ hf₂ hc₂=>
      have k:(fun j=> (match j with | 0=> c₁ | j + 1=> f₁' j) +
          (match j with | 0=> c₂ | j + 1=> f₂' j))=
          (fun j=> match j with | 0=> c₁ + c₂ | j + 1=> f₁' j + f₂' j):= by
        funext j;cases j <;> rfl
      have l:(c₁ + B * v₁') + (c₂ + B * v₂')= (c₁ + c₂) + B * (v₁' + v₂'):= by
        rw[Nat.mul_add];omega
      rw[k,l]
      exact .step (c₁ + c₂) (ih hf₂) (Nat.add_le_add hc₁ hc₂)
lemma ak0.scale {B:Nat} {f:Nat->Nat} {v m:Nat} (k:Nat)
    (a:ak0 B f v m):ak0 B (fun j=> k * f j) (k * v) (k * m):= by
  induction a with
  | done=>
    have b:(fun _:Nat=> k * 0)= fun _=> 0:= by funext _;simp
    rw[b,Nat.mul_zero];exact .done
  | @step f' v' m' c _ hc ih=>
    have a:(fun j=> k * (match j with | 0=> c | j + 1=> f' j))=
        (fun j=> match j with | 0=> k * c | j + 1=> k * f' j):= by
      funext j;cases j <;> rfl
    have d:k * (c + B * v')= k * c + B * (k * v'):= by
      rw[Nat.mul_add,Nat.mul_left_comm]
    rw[a,d]
    exact .step (k * c) ih (Nat.mul_le_mul_left k hc)
lemma ak0.zero_eq {B:Nat} (e:0 < B) {f:Nat->Nat} {v m:Nat}
    (h:ak0 B f v m) (g:v= 0): ∀ j,f j= 0:= by
  induction h with
  | done=> intro _;rfl
  | @step f' v' _ c _ _ ih=>
    have a:c= 0:= by omega
    have b:v' = 0:= by
      have:B * v' = 0:= by omega
      rcases Nat.mul_eq_zero.mp this with d | d
      · omega
      · exact d
    intro j;cases j with
    | zero=> exact a
    | succ j=> exact ih b j
lemma ak0.eqz {B:Nat} (q:0 < B) {k a:Nat->Nat} {o e n d:Nat}
    (b:n < B) (c:d < B) (p:ak0 B k o n) (m:ak0 B a e d)
    (f:o= e): ∀ j,k j= a j:= by
  induction p generalizing a e d with
  | done=> intro j;exact(ak0.zero_eq q m f.symm j).symm
  | @step f₁' v₁' m₁' c₁ h₁' hc₁ ih=>
    cases m with
    | done=> intro j;exact ak0.zero_eq q (.step c₁ h₁' hc₁) f j
    | @step f₂' v₂' m₂' c₂ h₂' hc₂=>
      have g:c₁ < B:= Nat.lt_of_le_of_lt hc₁ b
      have h:c₂ < B:= Nat.lt_of_le_of_lt hc₂ c
      have l:= congrArg (· % B) f
      rw[Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt g,Nat.mod_eq_of_lt h] at l
      subst l
      have r:v₁' = v₂' := Nat.eq_of_mul_eq_mul_left q (Nat.add_left_cancel f)
      intro j;cases j with
      | zero=> rfl
      | succ j=> exact ih b c h₂' r j
lemma ak0.head_tail {B:Nat} (b:0 < B) {f:Nat->Nat} {v m:Nat}
    (d:m < B) (h:ak0 B f v m):
    f 0= v % B/\ak0 B (fun j=> f (j + 1)) (v / B) m:= by
  cases h with
  | done=> exact⟨by simp,by simpa using ak0.done⟩
  | step c h' hc=>
    have a:c < B:= Nat.lt_of_le_of_lt hc d
    exact⟨by rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a],
           by rw[Nat.add_mul_div_left _ _ b,Nat.div_eq_of_lt a,Nat.zero_add];exact h'⟩
def ag8:List Int->(Nat->Int)->Int
  | [],_=> 0
  | x::xs,f=> f 0 * x + ag8 xs (fun j=> f (j + 1))
lemma a8L (env:List Int):ag8 env (fun _=> 0)= 0:= by
  induction env with
  | nil=> rfl
  | cons _ _ ih=> simp[ag8,ih]
lemma byD (env:List Int) (a b:Nat->Int):
    ag8 env (fun j=> a j + b j)= ag8 env a + ag8 env b:= by
  induction env generalizing a b with
  | nil=> simp[ag8]
  | cons _ _ ih=> simp only[ag8,ih];ring
lemma cbm (env:List Int) (k:Int) (f:Nat->Int):
    ag8 env (fun j=> k * f j)= k * ag8 env f:= by
  induction env generalizing f with
  | nil=> simp[ag8]
  | cons _ _ ih=> simp only[ag8,ih];ring
lemma byu (env:List Int) {a b:Nat->Int} (h: ∀ j,a j= b j):
    ag8 env a= ag8 env b:= by
  induction env generalizing a b with
  | nil=> rfl
  | cons _ _ ih=> simp only[ag8,h 0,ih (fun j=> h (j + 1))]
def aLx (env:List Int) (r:KH):Prop:=
  ∃ fp fn:Nat->Nat,
    ak0 B80 fp r.p r.r/\ak0 B80 fn r.n r.r ∧
    ag8 env (fun j=> (fp j:Int) - (fn j:Int)) ≤ 0
def ama (env:List Int):List KH->Prop
  | []=> True
  | r::rs=> aLx env r/\ama env rs
lemma enN (env:List Int):aLx env ⟨0,0,0⟩ :=
  ⟨fun _=> 0,fun _=> 0, .done, .done,by simp[a8L]⟩
lemma eod {env:List Int} {e f:KH}
    (m:aLx env e) (o:aLx env f):
    aLx env ⟨e.p + f.p,e.n + f.n,e.r + f.r⟩ := by
  obtain⟨c,a,k,g,s⟩ := m
  obtain⟨d,b,l,h,t⟩ := o
  refine⟨fun j=> c j + d j,fun j=> a j + b j,k.add l,g.add h, ?_⟩
  have q:ag8 env (fun j=> ((c j + d j:Nat):Int) - ((a j + b j:Nat):Int))=
      ag8 env (fun j=> (c j:Int) - (a j:Int)) +
      ag8 env (fun j=> (d j:Int) - (b j:Int)):= by
    rw[← byD];apply byu;intro j;push_cast;ring
  rw[q];linarith
lemma ena {env:List Int} (k:Nat) {r:KH} (h:aLx env r):
    aLx env ⟨k * r.p,k * r.n,k * r.r⟩ := by
  obtain⟨b,a,f,e,d⟩ := h
  refine⟨fun j=> k * b j,fun j=> k * a j,f.scale k,e.scale k, ?_⟩
  have c:ag8 env (fun j=> ((k * b j:Nat):Int) - ((k * a j:Nat):Int))=
      (k:Int) * ag8 env (fun j=> (b j:Int) - (a j:Int)):= by
    rw[← cbm];apply byu;intro j;push_cast;ring
  rw[c]
  exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) d
def a2O:Nat->List KH->List KH
  | 0,rs=> rs
  | _,[]=> []
  | k + 1,_::rs=> a2O k rs
lemma cQy {env:List Int}: ∀ (k:Nat) (rs:List KH),ama env rs->ama env (a2O k rs)
  | 0,_,h=> h
  | _ + 1,[],_=> trivial
  | k + 1,_::rs,⟨_,hrs⟩ => cQy k rs hrs
def bOB (a:KH):Bool:=
  Nat.blt a.r B80 && ((a.p >>> SH)== (a.n >>> SH)) && Nat.blt (a.n &&& M80) (a.p &&& M80)
def bcP:Nat->List KH->Nat->KH->Bool
  | 0,_,_,acc=> bOB acc
  | fuel + 1,ctx,wpack,acc=>
    if wpack== 0 then bOB acc
    else
      let d:= wpack &&& 63
      let e:= (wpack >>> 6) &&& 15
      let b:= if e== 15 then 128 else (e + 1) * 4
      let a:= wpack >>> 10
      let w:= a &&& ((1 <<< b) - 1)
      let c:= a >>> b
      match a2O d ctx with
      | []=> false
      | row::tail=>
        bcP fuel tail c ⟨acc.p + w * row.p,acc.n + w * row.n,acc.r + w * row.r⟩
def btg (b:List KH) (a:Nat):Bool:=
  bcP 32 b a ⟨0,0,0⟩
lemma cOe {xs:List Int} {b:KH}
    (r:aLx (1::xs) b) (d:bOB b= true):False:= by
  simp only[bOB,Bool.and_eq_true,beq_iff_eq,Nat.blt_eq,epT,eot] at d
  obtain⟨⟨e,c⟩,h⟩ := d
  obtain⟨l,k,p,n,m⟩ := r
  obtain⟨q,g⟩ := p.head_tail cdw e
  obtain⟨o,f⟩ := n.head_tail cdw e
  have a:= ak0.eqz cdw e e g f c
  have s:ag8 xs (fun j=> (l (j + 1):Int) - (k (j + 1):Int))= 0:= by
    rw[← a8L xs];apply byu;intro j;simp[a j]
  simp only[ag8,s,add_zero,mul_one] at m
  omega
lemma bW7 {xs:List Int}:
    ∀ (fuel:Nat) (ctx:List KH) (wpack:Nat) (acc:KH),
      ama (1::xs) ctx->aLx (1::xs) acc →
      bcP fuel ctx wpack acc= true->False
  | 0,_,_,_,_,hv,hok=> cOe hv hok
  | fuel + 1,ctx,wpack,acc,hctx,hv,hok=> by
    unfold bcP at hok
    split at hok
    · exact cOe hv hok
    · dsimp only at hok
      have a:= cQy (wpack &&& 63) ctx hctx
      cases hd:a2O (wpack &&& 63) ctx with
      | nil=> rw[hd] at hok;cases hok
      | cons row tail=>
        rw[hd] at hok a
        exact bW7 fuel tail _ _ a.2 (eod hv (ena _ a.1)) hok
def kY:List Int->Nat->Int
  | [],_=> 0
  | x::_,0=> x
  | _::xs,j + 1=> kY xs j
def lA (env:List Int):List (Nat × Int)->Int
  | []=> 0
  | (j,c)::ts=> c * kY env j + lA env ts
lemma eob (env:List Int) (a:List (Nat × Int)):
    lA env (a.map fun p=> (p.1, -p.2))= -lA env a:= by
  induction a with
  | nil=> simp[lA]
  | cons p a ih=> simp[lA,ih];ring
def aRa (a:KH) (p:Nat × Int):KH:=
  let(j,c):= p
  let k:= c.natAbs <<< (j * SH)
  if c ≥ 0 then ⟨a.p + k,a.n,a.r + c.natAbs⟩
  else ⟨a.p,a.n + k,a.r + c.natAbs⟩
def Rw (a:List (Nat × Int)):KH:=
  a.foldl aRa ⟨0,0,0⟩
lemma cPG (j c:Nat):
    ak0 B80 (fun i=> if i= j then c else 0) (c <<< (j * SH)) c:= by
  induction j with
  | zero=>
    have a:(fun i:Nat=> if i= 0 then c else 0)=
        (fun i:Nat=> match i with | 0=> c | _ + 1=> 0):= by
      funext i;cases i <;> rfl
    rw[a,Nat.zero_mul,Nat.shiftLeft_zero]
    simpa [Nat.mul_zero,Nat.add_zero] using ak0.step (B:= B80) c ak0.done (Nat.le_refl c)
  | succ j ih=>
    have a:(fun i:Nat=> if i= j + 1 then c else 0)=
        (fun i:Nat=> match i with | 0=> 0 | i + 1=> if i= j then c else 0):= by
      funext i;cases i <;> simp
    have b:c <<< ((j + 1) * SH)= 0 + B80 * (c <<< (j * SH)):= by
      rw[Nat.zero_add,Nat.shiftLeft_eq,Nat.shiftLeft_eq,bAy,
          Nat.add_mul,Nat.one_mul,Nat.pow_add];ring
    rw[a,b]
    exact ak0.step 0 ih (Nat.zero_le c)
lemma cO7 (env:List Int) (j:Nat) (c:Int):
    ag8 env (fun i=> if i= j then c else 0)= c * kY env j:= by
  induction env generalizing j with
  | nil=> simp[ag8,kY]
  | cons x xs ih=>
    cases j with
    | zero=> simp[ag8,kY,a8L]
    | succ j=> simp[ag8,kY,ih j]
lemma epz (env:List Int) (q:List (Nat × Int)):
    ∀ a g f,
      ak0 B80 g a.p a.r->ak0 B80 f a.n a.r →
      ∃ d b,
        ak0 B80 d (q.foldl aRa a).p (q.foldl aRa a).r ∧
        ak0 B80 b (q.foldl aRa a).n (q.foldl aRa a).r ∧
        ag8 env (fun i=> (d i:Int) - (b i:Int))=
        ag8 env (fun i=> (g i:Int) - (f i:Int)) + lA env q:= by
  induction q with
  | nil=>
    intro a g f t s
    exact⟨g,f,t,s,by simp[lA]⟩
  | cons p q ih=>
    intro a g f t s
    rcases p with ⟨j,c⟩
    simp only[List.foldl_cons,aRa,lA]
    split_ifs with v
    · have m:= t.add (cPG j c.natAbs)
      have k:= s.weaken (Nat.le_add_right a.r c.natAbs)
      obtain⟨d,b,l,h,u⟩ := ih ⟨a.p + c.natAbs <<< (j * SH),a.n,a.r + c.natAbs⟩ _ _ m k
      refine⟨d,b,l,h, ?_⟩
      have o:ag8 env (fun i=> ((g i + if i= j then c.natAbs else 0:Nat):Int) - (f i:Int))=
          ag8 env (fun i=> (g i:Int) - (f i:Int)) + c * kY env j:= by
        rw[← cO7 env j c, ← byD]
        apply byu;intro i
        by_cases e:i= j
        · subst e;simp only[ite_true];push_cast;rw[abs_of_nonneg v];ring
        · simp[e]
      linarith
    · have m:= t.weaken (Nat.le_add_right a.r c.natAbs)
      have k:= s.add (cPG j c.natAbs)
      obtain⟨d,b,l,h,u⟩ := ih ⟨a.p,a.n + c.natAbs <<< (j * SH),a.r + c.natAbs⟩ _ _ m k
      refine⟨d,b,l,h, ?_⟩
      have o:ag8 env (fun i=> (g i:Int) - ((f i + if i= j then c.natAbs else 0:Nat):Int))=
          ag8 env (fun i=> (g i:Int) - (f i:Int)) + c * kY env j:= by
        rw[← cO7 env j c, ← byD]
        apply byu;intro i
        by_cases e:i= j
        · subst e;simp only[ite_true];push_cast;rw[abs_of_neg oT];ring
        · simp[e]
      linarith
lemma aks {env:List Int} {a:List (Nat × Int)}
    (h:lA env a ≤ 0):aLx env (Rw a):= by
  obtain⟨c,b,e,d,g⟩ := epz env a ⟨0,0,0⟩ (fun _=> 0) (fun _=> 0) .done .done
  have f:ag8 env (fun _=> ((0:Nat):Int) - ((0:Nat):Int))= 0:= by
    simpa using a8L env
  exact⟨c,b,e,d,by linarith⟩
def aep:List KH->List KH->List KH
  | [],ctx=> ctx
  | r::rs,ctx=> r::aep rs ctx
lemma cQz {env:List Int}: ∀ {rs ctx:List KH},
    ama env rs->ama env ctx->ama env (aep rs ctx)
  | [],_,_,hctx=> hctx
  | _::_,_,⟨hr,hrs⟩,hctx=> ⟨hr,cQz hrs hctx⟩
def cb4 (env:List Int) (d:List (List KH)):Prop:=
  ∃ br ∈ d,ama env br
def ccU (env:List Int) (ds:List (List (List KH))):Prop:=
  ∀ d ∈ ds,cb4 env d
def bm1:Nat->List (List (List KH))->Option (List (List KH))
  | _,[]=> none
  | 0,d::_=> some d
  | k + 1,_::ds=> bm1 k ds
lemma eoq {env:List Int} {k:Nat} {ds:List (List (List KH))} {a:List (List KH)}
    (b:ccU env ds) (h:bm1 k ds= some a):cb4 env a:= by
  induction ds generalizing k with
  | nil=> simp[bm1] at h
  | cons d0 ds ih=>
    cases k with
    | zero=> simp[bm1] at h;subst h;exact b d0 (by simp)
    | succ k=> exact ih (fun x c=> b x (by simp[c])) h
mutual
inductive aNy where
  | L (w:Nat)
  | S (idx:Nat) (t:Int) (a b:aNy)
  | SLin (ts:List (Nat × Int)) (t:Int) (a b:aNy)
  | D (k:Nat) (bs:bAT)
inductive bAT where
  | nil
  | cons (h:aNy) (t:bAT)
end
mutual
def aOV (ds:List (List (List KH))) (c:List KH):aNy->Bool
  | .L w=> btg c w
  | .S idx t a b=>
    aOV ds (Rw [(0, -t),(idx,1)]::c) a &&
    aOV ds (Rw [(0,t + 1),(idx, -1)]::c) b
  | .SLin ts t a b=>
    aOV ds (Rw ((0, -t)::ts)::c) a &&
    aOV ds (Rw ((0,t + 1)::ts.map fun p=> (p.1, -p.2))::c) b
  | .D k bs=>
    match bm1 k ds with
    | none=> false
    | some brs=> bN5 ds c brs bs
def bN5 (ds:List (List (List KH))) (a:List KH):
    List (List KH)->bAT->Bool
  | [], .nil=> true
  | r::rs, .cons t ts=> aOV ds (aep r a) t && bN5 ds a rs ts
  | _,_=> false
end
mutual
lemma aUx {xs:List Int} {ds:List (List (List KH))}
    (c:ccU (1::xs) ds):
    ∀ (t:aNy) (ctx:List KH),ama (1::xs) ctx->aOV ds ctx t= true->False
  | .L w,ctx,hctx,hok=> bW7 32 ctx w ⟨0,0,0⟩ hctx (enN _) hok
  | .S idx t a b,ctx,hctx,hok=> by
    simp only[aOV,Bool.and_eq_true] at hok
    rcases le_or_gt (kY (1::xs) idx) t with e | d
    · apply aUx c a _ _ hok.1
      exact⟨aks (by simp[lA,kY];omega),hctx⟩
    · apply aUx c b _ _ hok.2
      exact⟨aks (by simp[lA,kY];omega),hctx⟩
  | .SLin ts t a b,ctx,hctx,hok=> by
    simp only[aOV,Bool.and_eq_true] at hok
    rcases le_or_gt (lA (1::xs) ts) t with e | d
    · apply aUx c a _ _ hok.1
      exact⟨aks (by simp[lA,kY];omega),hctx⟩
    · apply aUx c b _ _ hok.2
      exact⟨aks (by simp[lA,kY,eob];omega),hctx⟩
  | .D k bs,ctx,hctx,hok=> by
    unfold aOV at hok
    cases hg:bm1 k ds with
    | none=> rw[hg] at hok;cases hok
    | some brs=>
      rw[hg] at hok
      exact cOa c bs brs ctx hctx (eoq c hg) hok
lemma cOa {xs:List Int} {ds:List (List (List KH))}
    (a:ccU (1::xs) ds):
    ∀ (bs:bAT) (brs:List (List KH)) (ctx:List KH),
      ama (1::xs) ctx->cb4 (1::xs) brs->bN5 ds ctx brs bs= true->False
  | .nil,[],_,_,⟨_,hmem,_⟩,_=> by cases hmem
  | .nil,_::_,_,_,_,hok=> by cases hok
  | .cons _ _,[],_,_,_,hok=> by cases hok
  | .cons t ts,r::rs,ctx,hctx,⟨br,hmem,ao9⟩,hok=> by
    simp only[bN5,Bool.and_eq_true] at hok
    cases hmem with
    | head=> exact aUx a t _ (cQz ao9 hctx) hok.1
    | tail _ hmem' => exact cOa a ts rs ctx hctx ⟨br,hmem',ao9⟩ hok.2
end
def c5S:List aNy->bAT
  | []=> .nil
  | t::ts=> .cons t (c5S ts)
abbrev R:= Rw
abbrev V:= @aks
def D' (k:Nat) (a:List aNy):aNy:= .D k (c5S a)
end Core
end ep8
end LocalBCertL063

section UnitBetaRaw60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] jF
namespace ajb
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
set_option linter.unusedSectionVars false
private lemma ww (a b c M s R d e V q U g:Q)
  (n:d≠0) (m:M≠0)
  (k:s=M*e^8+d^8)
  (f:g^4*(a*b/M)=U^2*s) (p:q=U*d^4)
  (h:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8):
  ((g*e^2*d^2*(a*(V+M*R*e^2/d^2)))^2+s*q*(a*V))^2=
   ((g*e^2*d^2)^4*a^3*c+(g*e^2*d^2*a)^4*M^3*R^4)+(a*V*q*d^4)^2*s:=by
 have o:g^4*a*b=M*U^2*s:=by
  field_simp[m] at f
  linear_combination f
 have j:a*(V+M*R*e^2/d^2)^4=c+b*V^2+a*M^3*R^4:=by
  have l:a*M^3*s*R^4/d^8=a*(M*R*e^2/d^2)^4+a*M^3*R^4:=by
   rw[k]
   field_simp[n]
  rw[show (V+M*R*e^2/d^2)^4=V^4+(M*R*e^2/d^2)^4 from
   add_pow_char_pow V (M*R*e^2/d^2) 2 2,h,l]
  linear_combination -(CharTwo.add_self_eq_zero (b*V^2))-(CharTwo.add_self_eq_zero (a*M^3*R^4))
 rw[add_sq,(CharTwo.two_eq_zero:(2:Q)=0),zero_mul,zero_mul,add_zero,p]
 generalize V+M*R*e^2/d^2=W at j ⊢
 linear_combination (g*e^2*d^2)^4*a^3*j +
  a^2*V^2*e^8*d^8*o+a^2*V^2*U^2*d^8*s*k +
  (a^2*V^2*U^2*d^8*s*M*e^8)*(CharTwo.two_eq_zero:(2:Q)=0)
private lemma wr (a b c M s R d e V q U g:Q)
 (k:d≠0) (m:M≠0) (p:g≠0) (n:e≠0)
 (j:s=M*e^8+d^8)
 (f:g^4*(a*b/M)=U^2*s) (o:q=U*d^4)
 (h:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8):
 ((a*(V+M*R*e^2/d^2))^2+s*q/(g*e^2*d^2)^2*(a*V))^2=
 a^3*c+a^4*M^3*R^4+(a*V*(q/(g*e^2)^2))^2*s:=by
 have l:=ww a b c M s R d e V q U g k m j f o h
 generalize V+M*R*e^2/d^2=W at l ⊢
 apply mul_left_cancel₀ (pow_ne_zero 4 (mul_ne_zero (mul_ne_zero p (pow_ne_zero 2 n)) (pow_ne_zero 2 k)))
 calc
  _=((g*e^2*d^2*(a*W))^2+s*q*(a*V))^2:=by field_simp
  _=((g*e^2*d^2)^4*a^3*c+(g*e^2*d^2*a)^4*M^3*R^4)+(a*V*q*d^4)^2*s:=l
  _=_:=by field_simp
lemma am9 (x:F) (a b c M s R d e V q U g:Q)
 (α ρ τ δ θ t B:ℤ)
 (l:At x a α) (p:At x R ρ) (m:At x d τ) (k:At x e 0)
 (o:At x g 0) (v:At x M δ) (r:At x s δ) (w:At x q θ)
 (N:Ge x c 0) (O:Ge x (∂ (a*V)) 0)
 (j:s=M*e^8+d^8)
 (f:g^4*(a*b/M)=U^2*s) (J:q=U*d^4)
 (h:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8)
 (tt:t=θ+δ-4*τ) (S:0≤t) (z:0≤B)
 (T:2*B-1≤3*α) (W:2*B-1≤4*α+3*δ+4*ρ)
 (b3:max 0 (-(α+δ+ρ-2*τ))+B≤θ) (ds:0≤δ) (jl:2≤α+ρ+6*τ):
 aoe x (a*s*R/(e^3*d)^2) (s*q/(g*e^2*d^2)^2) (a*V) (a*(V+M*R*e^2/d^2))
  (a*R*(d/e)^6) (α+δ+ρ-2*τ) t B:=by
 have D:=m.1
 have H:=k.1
 refine⟨(((l.prod r).prod p).quot (((k.QB 3).prod m).QB 2)).scale oT,
  ((r.prod w).quot (((o.prod (k.QB 2)).prod (m.QB 2)).QB 2)).scale oT,O,
  ((l.prod p).prod ((m.quot k).QB 6)).lo oT,?_,?_,S,z⟩
 ·rw[j,mul_add a V]
  congr 1
  rw[show a*(M*R*e^2/d^2)=a*(M*R*e^2/d^2)+a*R*(d/e)^6+a*R*(d/e)^6 from
   (by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero])]
  congr 1
  field_simp
 ·intro n P
  refine Ge.hWK (i:=2*min B (max 0 (-(α+δ+ρ-2*τ))+B+n)-1) ?_ (le_refl _)
  rw[wr a b c M s R d e V q U g D v.1 o.1 H j f J h]
  have A:= (l.QB 3).ge.prod N
  have C:=((l.QB 4).prod (v.QB 3)).prod (p.QB 4)
  have y:=P.prod (w.quot ((o.prod (k.QB 2)).QB 2)).ge
  have u:=((y.prod y).prod r.ge)
  rw[←sq] at u
  exact((A.sum C.ge).sum u).aeE oT
end ajb
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitBetaRaw60

section UnitBetaGrid60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] jF
open ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
open ProximityPrize.SubmissionBinaryLower.ufn
namespace ajb
set_option linter.unusedSectionVars false
local notation "I" => BinaryIRSProfile.Index
variable {D:kA} {S:pX D} {p q r:K[X]}
variable {d:alJ S p q r} {g:K}
noncomputable def Bk (f:K[X]):G:=ext (ji f)
noncomputable def po (f:K[X]) (x:L):ℤ:=(f.map jK).rootMultiplicity x
noncomputable def alpha (d:alJ S p q r):G:=
 Bk (D.gj 2)*Bk d.source*ext d.R/(Bk d.e^3*Bk d.d)^2
noncomputable def ea7 (d:alJ S p q r) (g:K):G:=
 Bk d.source*Bk q/(Bk (C g)*Bk d.e^2*Bk d.d^2)^2
noncomputable def zv (S:pX D):G:=
 Bk (D.gj 2)*ext (Ec S)
noncomputable def wv (d:alJ S p q r):G:=
 Bk (D.gj 2)*(ext (Ec S)+Bk jF*ext d.R*Bk d.e^2/Bk d.d^2)
noncomputable def jv (d:alJ S p q r):G:=
 Bk (D.gj 2)*ext d.R*(Bk d.d/Bk d.e)^6
abbrev Lab (d:alJ S p q r) (g:K):=aI7 (alpha d) (ea7 d g)
def zz (a ρ τ y:ℤ):=a+y+ρ-2*τ
def tt (θ τ y:ℤ):=θ+y-4*τ
lemma aIV (x:L) (f:K[X]) (h:f≠0):At x (Bk f) (po f x):=by
 refine⟨(_root_.map_ne_zero ext).mpr (fun z=> h ((IsFractionRing.injective K[X] E)
   (by simpa using z))),?_⟩
 rw[Bk,extend_algebraMap,ord_algebraMap,po]
lemma sn (d:alJ S p q r):d.source≠0:=by
 intro h
 have k:=d.degree_source
 rw[h,natDegree_zero] at k
 omega
lemma gn (c:g^4=jF.coeff 1):g≠0:=
 fun h=> ue4.2.1 (by rw[←c,h,zero_pow oQ])
lemma ga (x:L) (c:g^4=jF.coeff 1):At x (Bk (C g)) 0:=
 (aIV x _ (C_ne_zero.mpr (gn c))).scale (by rw[po,map_C,rootMultiplicity_C,Nat.cast_zero])
lemma ra (d:alJ S p q r) (x:L):At x (ext d.R) (axB d x):=
 ⟨(_root_.map_ne_zero ext).mpr d.am0,rfl⟩
lemma ua (x:L):Ge x (∂ (zv S)) 0:=by
 right
 rw[zv,Bk,←map_mul,uh8,us8,extend_algebraMap,ord_algebraMap]
 positivity
lemma u0 (i:I) (h:Ge (uh4 i) (∂ (zv S)) 1):
 (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0:=by
 have c:D.f0.coeff 4=(D.Pj 2).comp (Polynomial.X^2):=D.uvp 2
 rw[coeff_map,c]
 let f:=(D.Pj 2).comp (Polynomial.X^2)
 change f.eval (BinaryIRSProfile.domain i)=0
 change Ge (jK (BinaryIRSProfile.domain i)) _ _ at h
 rw[zv,Bk,←map_mul,uh8,us8] at h
 by_contra b
 have d:f≠0:=fun n=>b (by rw[n,eval_zero])
 have a:=(aIV (jK (BinaryIRSProfile.domain i)) f d).up h
 rw[po,←eq_rootMultiplicity_map (jK).injective,rootMultiplicity_eq_zero b,Nat.cast_zero] at a
 omega
lemma e0 (x:L) (g:0< agn d x):po d.e x=0:=by
 have b:IsCoprime (d.d.map jK) (d.e.map jK):=d.coprime.map (Polynomial.mapRingHom jK)
 have c:=(Polynomial.map_ne_zero_iff (jK).injective).mpr d.d_ne
 unfold agn at g
 have f:(d.d.map jK).eval x=0:=(rootMultiplicity_pos c).mp oT
 unfold po
 rw[rootMultiplicity_eq_zero,Nat.cast_zero]
 intro a
 obtain⟨u,v,h⟩:=b
 have m:=congrArg (eval x) h
 rw[eval_add,eval_mul,eval_mul,eval_one,f,a,mul_zero,mul_zero,add_zero] at m
 exact zero_ne_one m
lemma e4 (F:aqF d) (h:2≤F.j) (x:L):∃ n:ℤ,po d.e x=4*n:=by
 have m:4∣2^F.j:=pow_dvd_pow 2 h
 have k:po d.e x=((2:ℕ)^F.j:ℤ)*((F.e0.map jK).rootMultiplicity x:ℤ):=by
  have u:=(aIV x _ d.e_ne).2
  rw[F.denominator,Bk,map_pow,map_pow] at u
  rw[F.denominator,←u]
  exact((aIV x _ F.e_nonzero).QB _).2
 rw[k]
 obtain⟨v,a⟩:=m
 refine⟨(v:ℤ)*(F.e0.map jK).rootMultiplicity x,?_⟩
 rw[←Nat.cast_pow,a,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
lemma lower (F:aqF d) (k:2≤F.j) (c:g^4=jF.coeff 1)
 (m:q≠0) (a:Lab d g) (x:L):
 bdm a.j (zz (ajn D x) (axB d x) (agn d x) (amX d x))
 (tt (po q x) (agn d x) (amX d x)) (a.kO x):=by
 obtain⟨n,l⟩:=e4 F k x
 have h:At x (Bk (D.gj 2)) (ajn D x):=aIV _ _ D.GV
 have f:At x (Bk d.source) (amX d x):=aIV _ _ (sn d)
 have b:At x (Bk d.d) (agn d x):=aIV _ _ d.d_ne
 have e:=(aIV x _ d.e_ne).scale l
 refine bdm.shift (n:=n) (a.fl ?_ ?_)
 ·exact(((h.prod f).prod (ra d x)).quot (((e.QB 3).prod b).QB 2)).scale (by unfold zz;omega)
 exact((f.prod (aIV x _ m)).quot ((((ga x c).prod (e.QB 2)).prod
  (b.QB 2)).QB 2)).scale (by unfold tt;omega)
end ajb
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitBetaGrid60

section UnitBetaPoint60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] jF
open ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
open ProximityPrize.SubmissionBinaryLower.ufn
namespace ajb
set_option linter.unusedSectionVars false
local notation "I" => BinaryIRSProfile.Index
variable {D:kA} {S:pX D} {p q r:K[X]}
variable {d:alJ S p q r} {g:K}
def al8 (x:L) (A T V W J:G) (a ρ τ y θ:ℤ):Prop:=
 ∀ b:ℤ,0≤ tt θ τ y->0≤ b->2*b-1≤3*a->2*b-1≤4*a+3*y+4*ρ→
  max 0 (-zz a ρ τ y)+b≤θ->0≤y->2≤a+ρ+6*τ→
  aoe x A T V W J (zz a ρ τ y) (tt θ τ y) b
lemma ready (c:g^4=jF.coeff 1) (r:q≠0) (x:L)
 (h:0< agn d x) (m:po jF x=amX d x):
 al8 x (alpha d) (ea7 d g) (zv S) (wv d) (jv d)
 (ajn D x) (axB d x) (agn d x) (amX d x) (po q x):=by
 intro b s l f j k t o
 have p:jF≠0:=fun z=> ue4.2.1 (by rw[z,coeff_zero])
 let v:=Hj (St D)/(ji d.e)^4
 have a:(ji (C g))^4*(ji (D.gj 2)*ji (D.gj 1)/ji jF)=v^2*ji d.source:=by
  rw[←map_pow,←C_pow,c,←map_mul]
  exact d.coefficient_form
 have n:Ge x (Bk (D.gj 0)) 0:=by right;rw[Bk,extend_algebraMap,ord_algebraMap];positivity
 refine am9 x (Bk (D.gj 2)) (Bk (D.gj 1)) (Bk (D.gj 0)) (Bk jF) (Bk d.source)
  (ext d.R) (Bk d.d) (Bk d.e) (ext (Ec S)) (Bk q) (ext v) (Bk (C g))
  (ajn D x) (axB d x) (agn d x) (amX d x)
  (po q x) (tt (po q x) (agn d x) (amX d x)) b
  (aIV x _ D.GV) (ra d x) (aIV x _ d.d_ne) ((aIV x _ d.e_ne).scale (e0 x h))
  (ga x c) ((aIV x _ p).scale m) (aIV x _ (sn d)) (aIV x _ r) n (ua x)
  ?_ ?_ ?_ ?_ (by unfold tt;omega) s l f j k t o
 ·simpa only[Bk,map_add,map_mul,map_pow] using congrArg (fun y=>ext (ji y)) d.source_form
 ·simpa only[Bk,map_div₀,map_mul,map_pow] using congrArg ext a
 ·simpa only[Bk,map_mul,map_pow] using congrArg ext (show ji q=v*ji d.d^4 from d.wronskian_form)
 ·simpa only[Bk,map_add,map_mul,map_pow,map_div₀] using congrArg ext d.quartic_value
variable {x:L} {A T V W J:G} {a ρ τ y θ:ℤ}
lemma al8.afX (h:al8 x A T V W J a ρ τ y θ)
 (d:aI7 A T) (l:y=1) (k:4≤τ) (g:0≤a) (e:0< tt θ τ y)
 (f:arb a ρ τ= -8\/arb a ρ τ=0):
 atD d.j a (zz a ρ τ y) (tt θ τ y) (d.kO x) (Ge x (∂ V) 1):=by
 let b:=min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (θ-max 0 (-zz a ρ τ y)))
 have c:aoe x A T V W J (zz a ρ τ y) (tt θ τ y) b:=by
  unfold arb at f
  unfold tt at e
  apply h b e.le<;>first | omega | (dsimp only[b,zz];omega)
 apply c.afX
 all_goals unfold arb at f;unfold tt at e;dsimp only[b,zz,tt];omega
end ajb
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitBetaPoint60

section UnitBetaExterior63
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] jF
open ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
open ProximityPrize.SubmissionBinaryLower.ufn
namespace ajb
set_option linter.unusedSectionVars false
local notation "I" => BinaryIRSProfile.Index
variable {D:kA} {S:pX D} {p q r:K[X]}
variable {d:alJ S p q r} {g:K}

/- At a zero budget exterior DJ with equal leading and middle orders,
   the two aCG products force the leading coefficient derivative
   to be a unit. The second level test instead gives a zero. -/
private lemma wl (x:L) (i j:Fin 3) (b:K[X])
 (a:b^2=(D.gj i*D.gj j).derivative) (S:pX D):
 Bk b^2*ext (Ec S)=
 Bk (D.gj i)*Bk ((D.Pj j).comp (Polynomial.X^2))+Bk (D.gj j)*Bk ((D.Pj i).comp (Polynomial.X^2)):=by
 unfold Bk
 rw[← map_pow,← map_pow,a,← map_mul,uy7]
 simp only[map_add,map_mul]

private lemma wu {x:L} {a u θ:ℤ} {b c e v q r A B C:G}
 (l:At x b a) (g:At x c a) (o:Ge x e 0) (f:At x v (-u))
 (j:At x q θ) (d:r=q*v^2)
 (p1:q^2*v=b*B+c*A) (p2:r^2*v=c*C+e*B)
 (k:Ge x A 1) (n:Ge x C 0)
 (p:0<a) (s:5*u=2*θ) (t:a<4*u):False:=by
 have w:Ge x (q^2*v) (a+1):=((j.QB 2).prod f).lo oT
 rw[p1] at w
 have m:Ge x B 1:=by
  have h:=w.cancel (g.ge.prod k)
  rw[mul_comm] at h
  exact(h.left l).aeE oT
 have z:Ge x (r^2*v) 1:=by
  rw[p2]
  exact((g.ge.prod n).aeE oT).add ((o.prod m).aeE oT)
 rw[d] at z
 have:= (((j.prod (f.QB 2)).QB 2).prod f).up z
 omega

private lemma wk (x:L) (p:K[X]):Ge x (Bk p) 0:=by
 right
 rw[Bk,extend_algebraMap,ord_algebraMap]
 positivity

lemma l4Y (b:aJM D p q r) (x:L) (a:L[X])
 (B:bg4 (ajn D x) (u2P D x)
   (axB d x) (agn d x) (amX d x) (po q x)
   (ord x (ext d.rootK)) (-ord x (ext (Ec S)+algebraMap L[X] G a)))
 (g:0<agn d x) (l:0<ajn D x)
 (h:arb (ajn D x) (axB d x) (agn d x)=0)
 (e:ajn D x=u2P D x) (k:Ge x (∂ (zv S)) 1):False:=by
 let m:= -ord x (ext (Ec S)+algebraMap L[X] G a)
 have c:0<m/\5*m=2*po q x/\ajn D x<4*m:=by
  have o:=B.determinant_order
  have t:=B.plane_pole
  have u:=B.wronskian_order
  have j:=B.source_unit_at_denominator_root g
  have f:=B.minimum_alternative
  unfold arb at h
  dsimp only[m]
  clear*-o t u j f h e l g
  rcases f with f|f|f<;> first | lia | omega
 have v:At x (ext (Ec S)) (-m):=by
  have j:Ge x (algebraMap L[X] G a) 0:=by
   right;rw[ord_algebraMap];positivity
  have s:At x (ext (Ec S)+algebraMap L[X] G a) (-m):=by
   constructor
   ·intro z
    have g:=c.1
    dsimp only[m] at g
    rw[z,uli] at g
    omega
   ·dsimp only[m];omega
  have n:=s.plus j oT
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at n
 rw[zv,Bk,←map_mul,uh8,us8] at k
 exact wu (r:=Bk r) (aIV x _ D.GV)
  ((aIV x _ b.middle).scale e.symm) (wk x (D.gj 0)) v
  (aIV x _ b.qNonzero) (by simpa only[Bk,map_mul,map_pow] using congrArg ext d.centre)
  (wl x 2 1 q b.qSquare S) (wl x 1 0 r b.rSquare S)
  k (wk x _) l c.2.1 c.2.2

lemma lNj {a H ρ τ y θ γ m:ℤ} {x:L} {A T V W J:G}
 (B:bg4 a H ρ τ y θ γ m)
 (b:aI7 A T) (R:0<τ->al8 x A T V W J a ρ τ y θ)
 (f:0<τ->0<a->arb a ρ τ=0->a=H->Ge x (∂ V) 1->False)
 (c:2≤b.j) (k:8≤τ) (h:3≤a) (e:arb a ρ τ=0) (d:a=H):False:=by
 have n:=B.source_unit_at_denominator_root oT
 have l:=B.wronskian_order
 have g:tt θ τ y=a:=by unfold tt;omega
 apply f oT oT e d
 unfold arb at e
 have C:=R oT (a+2) oT oT oT oT
  (by unfold zz;omega) oT oT
 exact C.cY6 (b.sz c) oT

lemma jWr {a H ρ τ y θ γ m:ℤ} {x:L} {A T V W J:G}
 (B:bg4 a H ρ τ y θ γ m)
 (b:aI7 A T) (R:0<τ->al8 x A T V W J a ρ τ y θ)
 (c:3≤b.j) (k:τ=32) (h:a=2) (e:arb a ρ τ=0) (g:a=H):False:=by
 have n:=B.source_unit_at_denominator_root oT
 have l:=B.wronskian_order
 unfold arb at e
 have C:=R oT 0 (by unfold tt;omega) le_rfl oT oT
  (by unfold zz;omega) oT oT
 rw[show zz a ρ τ y= -50 by unfold zz;omega,show tt θ τ y=2 by unfold tt;omega] at C
 have d:=C.shift (b.az oT) (b.rr oT) (i:= -24) oQ
 have f:=d.shift (b.rz c) (b.uu c) (i:= -11) oQ
 have:=f.agX.1 oQ
 omega
/- A common comparison on the domain and away from the domain.
   The middle polynomial has order H+y. The aed equations for q
   and r share the middle coefficient B. If the first coefficient A
   vanished too deeply,the first equation would force a deep zero of
   B,contradicting the exact order on the left in the second equation. -/
private lemma wt {x:L} {a h m θ j:ℤ} {b c e v q r A B C:G}
 (o:At x b a) (g:At x c h) (y:Ge x e 0) (f:At x v (-m))
 (k:At x q θ) (d:r=q*v^2)
 (p1:q^2*v=b*B+c*A) (p2:r^2*v=c*C+e*B)
 (l:Ge x A j) (t:Ge x C 0)
 (D:a<4*m) (up:2*θ-5*m<h):j+h≤a+2*θ-5*m:=by
 by_contra! p
 let n:=2*θ-5*m
 have w:Ge x (q^2*v) (a+n+1):=((k.QB 2).prod f).lo (by dsimp only[n];omega)
 rw[p1] at w
 have s:Ge x B (n+1):=by
  have h:=w.cancel ((g.ge.prod l).aeE (by dsimp only[n];omega))
  rw[mul_comm] at h
  exact(h.left o).aeE oT
 have z:Ge x (r^2*v) (n+1):=by
  rw[p2]
  exact((g.ge.prod t).aeE (by dsimp only[n];omega)).add ((y.prod s).aeE oT)
 rw[d] at z
 have u:=(((k.prod (f.QB 2)).QB 2).prod f).up z
 dsimp only[n] at u
 omega

def u9T (x:L) (V:G) (a H ρ τ y:ℤ):Prop:=
 8≤τ->a<4*(2*τ-ρ-y)->a-H-y<2*(2*τ-ρ-y)->8*a+20*ρ-8*τ+12*y<4*a→
 ∀ j:ℤ,Ge x (∂ V) j→
  4*j≤8*a+20*ρ-8*τ+12*y/\(1≤j->8≤8*a+20*ρ-8*τ+12*y)

private lemma wo {x:L} {m:ℤ} {v e:G}
 (d:0<m) (b:m= -ord x (v+e)) (c:Ge x e 0):At x v (-m):=by
 have u:At x (v+e) (-m):=by
  refine⟨?_,by omega⟩
  intro h;rw[h,uli] at b;omega
 have a:=u.plus c oT
 rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at a

private lemma wp (b:aJM D p q r) (x:L)
 (a H ρ τ y θ m:ℤ)
 (l:At x (Bk (D.gj 2)) a) (n:At x (Bk (D.gj 1)) (H+y))
 (v:At x (Bk q) θ) (data:alJ S p q r)
 (w:0≤a) (B:2*θ=a+H-y+8*τ)
 (g:0<m->At x (ext (Ec S)) (-m))
 (low:8≤τ->a<4*(2*τ-ρ-y)->a-H-y<2*(2*τ-ρ-y)->2*τ-ρ-y≤m):
 u9T x (zv S) a H ρ τ y:=by
 intro c t s f j k
 have p:=low c t s
 have even:Ge x (∂ (zv S)) (if j=1 then 2 else j):=by
  split_ifs with h
  ·by_cases z:∂ (zv S)=0
   ·exact Or.inl z
   have d:At x (∂ (zv S)) (ord x (∂ (zv S))):=⟨z,rfl⟩
   have o:∂ (∂ (zv S))=0:=by
    rw[zv,Bk,←map_mul,uh8,us8,
     uh8,ufU,VE.uif,map_zero,map_zero]
   have u:=d.even (Or.inl o)
   have A:=k.low z
   exact Or.inr oT
  exact k
 rw[zv,Bk,←map_mul,uh8,us8] at even
 have e:=wt (r:=Bk r) l n (wk x (D.gj 0)) (g oT)
  v (by simpa only[Bk,map_mul,map_pow] using congrArg ext data.centre)
  (wl x 2 1 q b.qSquare S) (wl x 1 0 r b.rSquare S)
  even (wk x _) oT oT
 split_ifs at e<;>omega

lemma hVc (a:aJM D p q r) (x:L) (b:L[X])
 (B:bg4 (ajn D x) (u2P D x)
   (axB d x) (agn d x) (amX d x) (po q x)
   (ord x (ext d.rootK)) (-ord x (ext (Ec S)+algebraMap L[X] G b))):
 u9T x (zv S) (ajn D x) (u2P D x)
   (axB d x) (agn d x) (amX d x):=by
 intro c
 have y:=B.source_unit_at_denominator_root oT
 have w:=B.wronskian_order
 refine wp a x _ _ _ _ _ _ (-ord x (ext (Ec S)+algebraMap L[X] G b)) (aIV x _ D.GV)
   ((aIV x _ a.middle).scale (by rw[y,add_zero];rfl))
   (aIV x _ a.qNonzero) d B.leading_nonnegative w ?_ ?_ c
 ·intro e
  apply wo e rfl
  right;rw[ord_algebraMap];positivity
 intro _ g f
 rcases B.minimum_alternative with h|h|h<;> first | lia | omega

private lemma wC (i:I):
  jF≠0/\jF.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain⟨a,e,_⟩:=ue4
 have b:jF.derivative≠0:=by rw[a];exact C_ne_zero.mpr e
 have c:jF≠0:=fun z=> b (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero jF
  (BinaryIRSProfile.domain i) b
 rw[a,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos c).mpr (ujw i)
 exact⟨c,by omega⟩

lemma gat (b:aJM D p q r) (i:I) (a:K[X])
 (B:aOI (D.k i) (byG D i) (cbW D i)
   (ctM d i) (cTO d i) (d.source.rootMultiplicity (BinaryIRSProfile.domain i))
   (q.rootMultiplicity (BinaryIRSProfile.domain i)) (ord (BinaryIRSProfile.domain i) d.rootK)
   (-ord (BinaryIRSProfile.domain i) (Ec S+ji a))):
 u9T (uh4 i) (zv S) (byG D i) (cbW D i)
   (ctM d i) (cTO d i) (d.source.rootMultiplicity (BinaryIRSProfile.domain i)):=by
 intro j
 let x:=BinaryIRSProfile.domain i
 have y:=B.source_order.trans (ite_eq_left oT)
 have c (f:K[X]) (fn:f≠0):At (uh4 i) (Bk f) (f.rootMultiplicity x):=by
  apply(aIV _ _ fn).scale
  unfold po
  change ((f.map jK).rootMultiplicity (jK x):ℤ)=_
  rw[←eq_rootMultiplicity_map (jK).injective]
 have n:cbW D i+1=((D.gj 1).rootMultiplicity x:ℤ):=by
  have m (P:K[X]) (l:P≠0):ji P≠0:=
   fun v=> l ((IsFractionRing.injective K[X] E) (by simpa using v))
  obtain⟨o,s⟩:=wC i
  unfold cbW
  rw[Xq _ (m _ b.middle) (m _ o),ord_algebraMap,ord_algebraMap,s,Nat.cast_one]
  exact sub_add_cancel _ _
 refine wp b (uh4 i) _ _ _ _ _ _ (-ord (BinaryIRSProfile.domain i) (Ec S+ji a))
   (c _ D.GV) ((c _ b.middle).scale (by rw[y,n]))
   (c _ b.qNonzero) d B.leading_nonnegative B.wronskian_order ?_ ?_ j
 ·intro g
  apply wo (e:=Bk a) g
  ·have l:Ec S+ji a≠0:=by
    intro z;rw[z,uli] at g;omega
   rw[Bk,←map_add]
   exact congrArg Neg.neg (aWQ jK x _ l).symm
  exact wk _ _
 intro _ w u
 have t:0≤ufX (D.k i):=by unfold ufX;split_ifs<;>decide
 rcases B.caK with h|h|h<;> first | lia | omega

variable {x:L} {A T V W J:G} {a H ρ τ y θ:ℤ}
lemma al8.jc0 (B:al8 x A T V W J a ρ τ y θ)
 (c:0≤a) (f:0≤y) (e:8≤τ) (b:0≤tt θ τ y) (d:-12≤8*a+20*ρ-8*τ)
 (g:y≤1):
 aoe x A T V W J (zz a ρ τ y) (tt θ τ y) (Sk a ρ τ y (tt θ τ y)):=by
 apply B _ b
 all_goals simp only[Sk,tt,zz] at b ⊢ <;> omega

lemma al8.aoP (B:al8 x A T V W J a ρ τ y θ)
 (c:aI7 A T) (f:u9T x V a H ρ τ y)
 (D:0≤a) (M:0≤y) (n:8≤τ) (N:0≤tt θ τ y) (d:-12≤8*a+20*ρ-8*τ)
 (O:y≤1):
 eHC c.j a H ρ τ y (tt θ τ y) (c.kO x):=by
 let z:=zz a ρ τ y
 let t:=tt θ τ y
 let b:=Sk a ρ τ y t
 have C:aoe x A T V W J z t b:=B.jc0 D M n N d O
 have fl:=c.fl C.af C.tf
 have R (h:2≤c.j):aoe x c.R T (V+A) (W+c.R) J (XB z t) t b:=
  C.shift (c.az oT) (c.rr h) (by
   have p:=fl.az oT
   have q:=fl.sz h
   unfold XB;omega)
 have U (h:3≤c.j):aoe x c.U T (V+A+c.R) (W+c.R+c.U) J (ayq z t) t b:=
  (R oT).shift (c.rz h) (c.uu h) (by
   have p:=fl.rz h
   have q:=fl.sz oT
   unfold ayq XB;omega)
 refine⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·intro e;rw[c.f0 e];exact C.bED (c.a e)
 ·intro e h;rw[c.f1 e];exact C.cKu (c.s e) h
 ·intro e;rw[c.f2 e];exact(R e.ge).bED (c.r e)
 ·intro e;rw[c.f3 e];exact(U e.ge).bED (c.u e)
 ·intro h l k m
  have e:=C.eVs
  rw[c.sz h,zero_mul,zero_add,mul_comm] at e
  exact(f n l k m _ (e.left C.tf)).1
 ·intro h l k m g o w v
  change 3≤t at w
  change 3≤t+XB z t at v
  have e:=(R oT).HO (c.rz h) oT o
  rw[ufR,c.az oT,add_zero] at e
  exact(not_le_of_gt g) ((f n l k m _ e).2 le_rfl)
 intro h l k m g o w v
 change 3≤t at w
 change 3≤t+ayq z t at v
 have e:=(U oT).HO (c.uz h) oT o
 rw[ufR,ufR,c.az oT,c.rz oT,add_zero,add_zero] at e
 exact(not_le_of_gt g) ((f n l k m _ e).2 le_rfl)
end ajb
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitBetaExterior63

section UnitBetaEarlyRule68
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] jF
open ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
open ProximityPrize.SubmissionBinaryLower.ufn
namespace ajb
set_option linter.unusedSectionVars false

/-- The first two aiJ of the derivative apX only depend on agX.
At the next step it suffices to coH both input orders are even. -/
structure enP (l:ℕ) (z t φ:ℤ):Prop where
 first:l= 0 → -(z%2) ≤ φ
 firstEven:1 ≤ l->z%2= 0
 second:l= 1 → -(t%2) ≤ φ
 secondEven:2 ≤ l->t%2= 0

lemma lbz {l:ℕ} {z t φ n:ℤ}
 (f:bdm l (z-6*n) (t-4*n) φ):enP l z t φ:= by
 have a:(z-6*n)%2= z%2:= by omega
 have b:(t-4*n)%2= t%2:= by omega
 exact⟨fun h=> by simpa only[a] using f.a h,
        fun h=> by simpa only[a] using f.az h,
        fun h=> by simpa only[b] using f.s h,
        fun h=> by simpa only[b] using f.sz h⟩

variable {D:kA} {S:pX D} {p q r:K[X]}
variable {d:alJ S p q r} {g:K}

/-- No divisibility condition on the denominator order is btI OX. -/
lemma uAuC (c:g^4=jF.coeff 1) (l:q≠0) (a:Lab d g) (x:L):
 enP a.j (zz (ajn D x) (axB d x) (agn d x) (amX d x))
 (tt (po q x) (agn d x) (amX d x)) (a.kO x):= by
 have k:At x (Bk (D.gj 2)) (ajn D x):=aIV _ _ D.GV
 have h:At x (Bk d.source) (amX d x):=aIV _ _ (sn d)
 have b:At x (Bk d.d) (agn d x):=aIV _ _ d.d_ne
 have f:=aIV x _ d.e_ne
 refine lbz (n:=po d.e x) (a.fl ?_ ?_)
 · exact(((k.prod h).prod (ra d x)).quot (((f.QB 3).prod b).QB 2)).scale (by unfold zz;omega)
 · exact((h.prod (aIV x _ l)).quot ((((ga x c).prod (f.QB 2)).prod
     (b.QB 2)).QB 2)).scale (by unfold tt;omega)

def uiu (a ρ τ y t:ℤ):Prop:=
 0 < τ/\0 ≤ t/\0 ≤ Sk a ρ τ y t/\2 ≤ a+ρ+6*τ

structure fJ7 (l:ℕ) (z t b φ:ℤ):Prop where
 agX:(z < 0->z%2= 0)/\(t+z < 0->(t+z)%2= 0)
 first:l= 0->afN z t b ≤ φ
 second:l= 1->z < 0->min (b-1) t-z-t ≤ φ
 Xd:2 ≤ l →
   (XB z t < 0->XB z t%2= 0) ∧
   (t + XB z t < 0->(t + XB z t)%2= 0)

lemma al8.bag {x:L} {A T V W J:G} {a ρ τ y θ:ℤ}
 (B:al8 x A T V W J a ρ τ y θ) (b:aI7 A T)
 (c:2≤b.j) (h:τ=2) (f:tt θ τ y=2) (l:a+y=4) (m:ρ=0)
 (k:0≤y) (o:y≤1):False:=by
 have C:=B 4 oT oQ oT oT
   (by unfold zz;unfold tt at f;omega) k oT
 rw[f,show zz a ρ τ y=0 by unfold zz;omega] at C
 have g:At x V 0:=by
  have p:=(C.af.plus C.jf oQ).plus C.wlo oQ
  rw[C.wf,add_comm V,←add_assoc,CharTwo.add_self_eq_zero,zero_add] at p
  exact p
 obtain⟨e,n⟩:=eh9 (C.tf.prod g) C.base oQ
 have d:Ge x (∂ W) 1:=by
  rw[C.wf,ufR,ufR,b.az oT,zero_add]
  exact(C.cY6 (b.sz c) oQ).add (C.jf.diff oQ)
 have w:At x W (ord x W):=⟨n,rfl⟩
 have:=w.even (d.aeE oT)
 omega

lemma al8.lco {x:L} {A T V W J:G} {a ρ τ y θ:ℤ}
 (B:al8 x A T V W J a ρ τ y θ) (c:aI7 A T)
 (m:0≤y) (k:uiu a ρ τ y (tt θ τ y)):
 fJ7 c.j (zz a ρ τ y) (tt θ τ y)
   (Sk a ρ τ y (tt θ τ y)) (c.kO x):= by
 let z:=zz a ρ τ y
 let t:=tt θ τ y
 let b:=Sk a ρ τ y t
 obtain⟨_,l,e,g⟩:=k
 have C:aoe x A T V W J z t b:= by
  refine B _ l e ?_ ?_ ?_ m g
  all_goals simp only[b,Sk,t,tt,z,zz] <;> omega
 have f:=c.fl C.af C.tf
 refine⟨C.agX,?_,?_,?_⟩
 · intro h
   rw[c.f0 h]
   exact C.bED (c.a h)
 · intro h d
   rw[c.f1 h]
   exact C.cKu (c.s h) d
 · intro h
   have R:aoe x c.R T (V+A) (W+c.R) J (XB z t) t b:=
     C.shift (c.az oT) (c.rr h) (by
       have p:=f.az oT
       have q:=f.sz h
       unfold XB
       omega)
   exact R.agX

end ajb
end ProximityPrize.SubmissionBinaryLower.ubQ
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
/-- At the two aot levels,agX is available even when the
bEW full apX cannot yet be used. Further down only the
agX aM1,independent of the kO,are required. -/
structure aa8 (j:ℕ) (a ρ τ y t φ:ℤ):Prop where
 floor:enP j (zz a ρ τ y) t φ
 bag:2≤j→τ=2->t=2->a+y=4→ρ=0->0≤y->y≤1->False
 law:uiu a ρ τ y t →
   fJ7 j (zz a ρ τ y) t (Sk a ρ τ y t) φ

def dgR (p:KP) (r:tK) (h:ℤ) (l j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ →
 cel a ρ τ->aa8 j a ρ τ y t φ →
 r.den*(a%2)+r.Qi k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (BG h τ) φ+r.node k+(r.i*i+r.m*m)


end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end UnitBetaEarlyRule68

section UnitBetaLocal0Step63
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
open ep8 ep8.aNy
namespace m4i
def Wa:=L 0x1000400
def Wb:=L 0x4191000800
def Wc:=L 0x10284192001000
def Wd:=L 0x41a4040400
def We:=L 0x41a4038400
def Wq:=L 0x140580008043024c0a2011850431002c00
def Wo:=L 0x10284162001000
def Wp:=L 0x10284152001000
def Wf:=L 0x100c400
def Wg:=L 0x1004400
def Wh:=L 0x4241000800
def Wi:=L 0x41e1004800
def Wj:=L 0x41d1000800
def Wk:=L 0x41b1000800
def Wl:=L 0x41a1000800
def Wm:=L 0x4151000800
def Wn:=L 0x4141000800
end m4i
open m4i

private lemma wx {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (F:(4:ℤ)∣τ)
 (T:3 ≤ l/\l ≤ 4):
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32624*(y)-1703462*(τ)+2129330*((BG 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have W:=s.intt
 have mh:=s.low oQ
 have u:=s.node oQ
 obtain⟨d,U⟩:=s.z rfl
 have f:=s.fl T.2
 have az:=f.az oT
 have sz:=f.sz oT
 have rz:=f.rz oT
 have P:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have hp (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at hp
 have f4:0 ≤ (a%2)/\0 ≤ 1-(a%2):= by omega
 have f5:0 ≤ a-(a%2):= by clear*-ha;omega
 have f6:0 ≤ 2*t-a-H-y/\0 ≤ -(2*t-a-H-y):= by clear*-W;omega
 have f7:0 ≤ a:= by clear*-ha;omega
 have f9:0 ≤ i:= by clear*-hn;omega
 have w:0 ≤ m:= by clear*-mn;omega
 have g:0 ≤ τ-2*(τ/2)/\0 ≤ -(τ-2*(τ/2)):= by clear*-F;omega
 have k:0 ≤ (ρ)-2*(ρ/2)/\0 ≤ 1-(ρ)+2*(ρ/2):= by omega
 have x:0 ≤ H+1:= by clear*-mh;omega
 have A:0 ≤ (8*a+20*ρ-8*τ)+12:= by clear*-d;omega
 have B:0 ≤ (BG 4 τ):= by unfold BG;split_ifs <;> omega
 have C:0 ≤ (BG 4 τ)-τ+4:= by unfold BG;split_ifs <;> omega
 have D:0 ≤ 7-τ\/0 ≤ τ-9\/0 ≤ (BG 4 τ)-τ:= by unfold BG;split_ifs <;> omega
 have n:0 ≤ y/\0 ≤ 1-y:= by clear*-u;split_ifs at u <;> omega
 have J:0 ≤ -τ/\0 ≤ -y\/0 ≤ τ-1/\0 ≤ y-1:= by clear*-u;split_ifs at u <;> omega
 have M:0 ≤ -τ\/0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16\/0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20:= by clear*-hp;omega
 have N:0 ≤ τ-1\/0 ≤ (8*a+20*ρ-8*τ)-a+13:= by clear*-U;omega
 have o:0 ≤ τ-4*(τ/4)/\0 ≤ -(τ-4*(τ/4)):= by clear*-F;omega
 have p:0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):= by clear*-az;omega
 have q:0 ≤ t-2*(t/2)/\0 ≤ -(t-2*(t/2)):= by clear*-sz;omega
 have r:0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):= by clear*-P;omega
 have j:0 ≤ τ:= by exact s.ht
 have hq:τ%8=0/\BG 4 τ=τ\/4≤τ/\BG 4 τ=τ-4∨τ<4/\BG 4 τ=0:=by have hh:=s.ht;clear*-hh;unfold BG;split_ifs<;>omega
 by_contra! c
 have v:0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32624*(y)-1703462*(τ)+2129330*((BG 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243):= by clear*-c;omega
 refine aUx (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(BG 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) ≤ a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,-16),(1,-4),(2,-4),(3,-20),(4,8)]],[R [(0,-13),(1,-7),(2,3),(3,-20),(4,24)]],[R [(0,-20),(1,-5),(3,-20),(4,40)]]],[[R [(0,1),(4,-1)]],[R [(0,-13),(1,-7),(3,-20),(4,8)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]]]) ?_ (D' 1 [D' 4 [D' 3 [L 0x1010400,L 0x7f70101835f30067f8c1416a61705136d9f1003775c40fcf1c1002e04a050500367753950846038140],L 0x1008400,D' 3 [Wf,L 0x40b3d026a61705136d9f1003775c40fcf1c1002e04a05050001fdc04019bd7254180f3f950446038140]],S 13 0 (L 0x40b1000800) (S 14 0 (L 0x102840b2001000) (S 12 0 (S 20 (-2) (D' 0 [L 0x404b30020002c11e0041810d604040102000,D' 2 [Wa,L 0x802c4012011d004c00d004020104400,L 0x380c10100b847701054435c100e0402c100c00,L 0x280c5000c8475013c0364100a04064100c00],L 0x5ab181493b7e79503e6944140c1abd850127618018496d7545009883d142b5630404a872ec1812c10306d41045ab180501181dc3d80]) (S 2 2 (S 1 0 (L 0x201500030148061020404040020001000c00) (S 16 0 (L 0x202840810104061001000) (S 18 (-3) (S 4 4 (L 0x1411c40e1411b001281008040) (S 13 2 Wn (S 14 1 (L 0x10284142001000) (D' 0 [L 0x41f4000400,D' 2 [Wa,L 0x10b511118669a84866045855bbf1c24ed2e9a61095208498096c82250485a888981614eb4660114e8bc981ae11442d44441c7b1984c8600b0fbdcd80,L 0x7020c00d031c031a113803a000400,L 0x1409f0314031e1128031e100400],L 0xb56304145583c5403bd710500d44ef14013f2450610a48dd140a6614412df0cc141c001573c10816ac6050c4d2b15d80])))) (S 20 (-1) (L 0x100840110748002001000) (S 3 0 (D' 2 [L 0x4164020400,S 6 3 (S 16 1 (L 0x801200e40110022011c504010044040) Wh) (L 0x13f65f46049bf4e41809bf520500593fd5455246e85005330a141133737460671c6100165bf48604604c52b54b50099b9ba180),L 0x45c4825007976c1427bdf36a6028de07d4078cad97613447b8d4034dc3b50d138635403613ea7604f44311712086219dd4e540,L 0x35c3410236d41c660172ac85402ce11b4611723f15401765ad50cf489854016054cb6046c41718ade52865eb1d40]) (L 0x19b90741869d52cb8605afa5f61805708ae8601a26d65406c201986105246e81805330a0504cdc83a1825be1980605804a19b9074070048dcfcf1c0)))))) (D' 4 [D' 2 [L 0x416401c400,L 0x7f701013b40af50067f8c14019f804176d9f1003775c40cf50441424018ab6fc1412cb7e950bf858100,L 0x7f7010143b198500f914c140f3c70400b134cd44db67c400ddd71043d411050500644e18d510911c100,L 0x17e50101ef5bc85025a224140323e3050139f465442923745029985104b7c330507006f0a737510911c100],D' 2 [Wa,L 0x17e501024dfa90500c659a54529237450299851034e38c402cb7e9141c0184cdcdd181137e9c8604bb0dd00,L 0x7f701023e4530503cf1c1002c4d335136d9f1003775c410f504414140191386354143b198504911c100,L 0x17e50102968890500c8f8c1404e7d19510a48dd140a6614412df0cc141c01bc29cdd41ef5bc8504911c100],L 0x4164014400]))) (S 18 (-3) (S 4 4 (L 0x40a1010406100c8002000800) (S 13 2 (L 0x4101000800) (S 14 1 (L 0x10284102001000) (D' 0 [L 0x41b4000400,S 13 4 (L 0x4131000800) (S 14 2 (L 0x10284132001000) (S 12 1 (D' 2 [Wf,L 0x646dae1809f4c0404a2747a1822df5cc500a9d7dd18344906c50045533143cadb6c5019da791411412d91b6b818054ebee8601e5f16540,L 0x7020c00d031c04e00e8021a100400,L 0x1409f031404a00c78421e100400]) (S 18 (-10) (S 3 4 (D' 2 [L 0x1014400,L 0x5682dc51607db2141949754176d9f1003775c40cae61514011a8bc50500054851c532b416e1401190ff86006a617140,L 0x30083019406c03060408000400,L 0x50594081e10e800f000400]) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-21) (S 4 13 (L 0x40610344001000800) (S 14 3 (L 0x4241001000) (S 12 2 (D' 2 [L 0x1008400,L 0x2372361405f9404046179161824d32ac5027e0ed1432923745029985103ab560c5031b49101c0448dc8d818013f0768600f1f1a540,L 0xc008015406c03b00210100400,L 0xf018504e1410c400]) (SLin [(1,1),(3,1),(4,-2),(5,1)] (-26) (S 4 16 (L 0x407c0185052141008040) (S 13 8 (L 0x41e1000800) (D' 2 [Wg,L 0x7f7030481f6c9429177c40cc66f50036d9f403775cc019f8040bd4111021050d973d006337a401180e100,L 0xb29dfd98023eb491c700db0d85d80252591c371105669bd801084d2760c600eb058010be66437044c49397d470508748103580,L 0xf018505214108400]))) (L 0x42e8dc50440fb64181cc6dd403530b814117dac606086db3e1406eeb840db9837140c21444060122fb58c0600fbb57140))))) (L 0x179741141103ed906057a74d00d4c2e05106db3e1406eeb8403d4b91027a822050a00e1eb7d0060169861140))) (S 1 0 (L 0xb1f55d1814dae7e0600b3f31d181207db2060489b01d401a985c0610db67c140ddd7040fd41101421012c4dae7e01c158faae8600aa4beb180) (S 6 0 (L 0x408101040d1000800) (S 16 0 (L 0x4271000800) (L 0x6c4f0618179b70c508569306181207db206046a5a9540d0e7b4504bab28418236d9f0503775c101d89e0c50bd411014110131756508180f36e18508d89e0c180))))))),L 0xb56304145583c5403bd710500d44ef14013f2450610a48dd140a6614412df0cc141c001573c10416ac6050c4d2b15d80])))) (L 0x5fc0d218218cf388604c55bd81807850185004c439d402e8aa10605a5894b1825ffd64500610e11431acc7706087044d2c4a58600bf81a4180))))]) [R [(0,6291244),(1,2257060),(2,1742940),(3,5735520),(4,-3997670),(5,-32624),(8,56791),(9,224671),(10,-1003588),(17,2129330)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(0,-1),(2,-1)],R [(0,-12),(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(4,-1)]] ?_ (by decide +kernel)
 · intro _ b;simp only[List.mem_cons,List.not_mem_nil,or_false] at b
   rcases b with rfl | rfl | rfl | rfl | rfl
   · rcases D with h|h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases J with ⟨O,e⟩|⟨O,e⟩
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[O]),V (by simp only[lA,kY];linarith only[e]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[O]),V (by simp only[lA,kY];linarith only[e]),trivial⟩
   · rcases M with h|h|h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases N with h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases hq with ⟨e,h2⟩|⟨e,h2⟩|⟨e,h2⟩
     · exact⟨_,.head _,V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),trivial⟩
 · (refine⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only[lA,kY])
   · linarith only[v]
   · linarith only[f4.1]
   · linarith only[f4.2]
   · linarith only[f5]
   · linarith only[f6.1]
   · linarith only[f6.2]
   · linarith only[f7]
   · linarith only[f9]
   · linarith only[w]
   · linarith only[g.1]
   · linarith only[g.2]
   · linarith only[k.1]
   · linarith only[k.2]
   · linarith only[x]
   · linarith only[A]
   · linarith only[B]
   · linarith only[C]
   · linarith only[n.1]
   · linarith only[n.2]
   · linarith only[o.1]
   · linarith only[o.2]
   · linarith only[p.1]
   · linarith only[p.2]
   · linarith only[q.1]
   · linarith only[q.2]
   · linarith only[r.1]
   · linarith only[r.2]
   · linarith only[j]
private lemma wy {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (b:3 ≤ l/\l ≤ 4):
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32624*(y)-1703462*(τ)+2129330*((BG 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have wf:=s.intt
 have mh:=s.low oQ
 have A:=s.node oQ
 have wc:=s.one rfl
 obtain⟨d,wd,we,first,tr⟩:=s.o rfl
 have f:=s.fl b.2
 have az:=f.az oT
 have sz:=f.sz oT
 have rz:=f.rz oT
 have z:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have hit (h₀:τ=4) (h₁:a=3) (h₂:ρ=0) (h₃:H=4):1 ≤ m:=s.hit rfl h₀ h₁ h₂ h₃ b.1 b.2
 have afX (h₀:8 ≤ τ) (h₁:8*a+20*ρ-8*τ= -8) (h₂:t+((a+y+ρ-2*τ+t)/2)<0):
    (t+((a+y+ρ-2*τ+t)/2))%4=0:=
  (s.afX b.2 h₀ (.inl ⟨rfl,h₁⟩)).odd b.1 h₂
 have hp (h:0<τ):=s.uv5 oQ h
 norm_num[ubQ.uhx,ubQ.ufX] at hp
 have f3:0 ≤ (a%2)-a+2*(a/2)/\0 ≤ -((a%2)-a+2*(a/2)):= by omega
 have f4:0 ≤ (a%2)/\0 ≤ 1-(a%2):= by omega
 have f5:0 ≤ a-(a%2):= by clear*-ha;omega
 have f6:0 ≤ 2*t-a-H-y/\0 ≤ -(2*t-a-H-y):= by clear*-wf;omega
 have f7:0 ≤ a:= by clear*-ha;omega
 have f8:0 ≤ τ:= by clear*-ht;omega
 have f9:0 ≤ i:= by clear*-hn;omega
 have C:0 ≤ m:= by clear*-mn;omega
 have k:0 ≤ τ-2*(τ/2)/\0 ≤ -(τ-2*(τ/2)):= by clear*-dv;omega
 have p:0 ≤ (ρ)-2*(ρ/2)/\0 ≤ 1-(ρ)+2*(ρ/2):= by omega
 have D:0 ≤ H+1:= by clear*-mh;omega
 have J:0 ≤ (8*a+20*ρ-8*τ)+8:= by clear*-d;omega
 have M:0 ≤ (BG 4 τ):= by unfold BG;split_ifs <;> omega
 have N:0 ≤ (BG 4 τ)-τ+4:= by unfold BG;split_ifs <;> omega
 have O:0 ≤ 7-τ\/0 ≤ τ-9\/0 ≤ (BG 4 τ)-τ:= by unfold BG;split_ifs <;> omega
 have q:0 ≤ y/\0 ≤ 1-y:= by clear*-A;split_ifs at A <;> omega
 have P:0 ≤ -τ/\0 ≤ -y\/0 ≤ τ-1/\0 ≤ y-1:= by clear*-A;split_ifs at A <;> omega
 have T:0 ≤ -τ\/0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15:= by clear*-hp;omega
 have U:0 ≤ τ-1\/0 ≤ (8*a+20*ρ-8*τ)-a+11:= by clear*-wd;omega
 have W:0 ≤ 1-a\/0 ≤ -H\/0 ≤ 3-τ\/0 ≤ i-1:= by clear*-wc;omega
 have F:0 ≤ (8*a+20*ρ-8*τ)+7\/0 ≤ H-a-1/\0 ≤ τ-1:= by clear*-d we;omega
 have r:0 ≤ τ-4*(τ/4)/\0 ≤ -(τ-4*(τ/4)):= by clear*-dv;omega
 have u:0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):= by clear*-az;omega
 have v:0 ≤ t-2*(t/2)/\0 ≤ -(t-2*(t/2)):= by clear*-sz;omega
 have w:0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):= by clear*-z;omega
 have x:0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t/\0 ≤ -(2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t):= by clear*-z;omega
 have wa:0 ≤ (8*a+20*ρ-8*τ)+7\/0 ≤ 7-τ\/0 ≤ t+((a+y+ρ-2*τ+t)/2)\/0 ≤ t+((a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4)/\0 ≤ 4*((t+(a+y+ρ-2*τ+t)/2)/4)-t-((a+y+ρ-2*τ+t)/2):= by clear*-afX d;omega
 have wb:0 ≤ τ-(5)\/0 ≤ (3)-τ\/0 ≤ a-(4)\/0 ≤ (2)-a\/0 ≤ ρ-(1)\/0 ≤ (-1)-ρ\/0 ≤ H-(5)\/0 ≤ (3)-H\/0 ≤ m-1:= by clear*-hit;omega
 have n:0 ≤ τ:= by exact s.ht
 have hq:τ%8=0/\BG 4 τ=τ\/4≤τ/\BG 4 τ=τ-4∨τ<4/\BG 4 τ=0:=by have hh:=s.ht;clear*-hh;unfold BG;split_ifs<;>omega
 by_contra! g
 have B:0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32624*(y)-1703462*(τ)+2129330*((BG 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3002490):= by clear*-g;omega
 refine aUx (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(BG 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) ≤ a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,-12),(1,-4),(2,-4),(3,-20),(4,8)]],[R [(0,-11),(1,-7),(2,3),(3,-20),(4,24)]],[R [(0,-15),(1,-5),(3,-20),(4,40)]]],[[R [(0,1),(4,-1)]],[R [(0,-11),(1,-7),(3,-20),(4,8)]]],[[R [(0,-1),(1,1)]],[R [(2,1)]],[R [(0,-3),(4,1)]],[R [(0,1),(8,-1)]]],[[R [(0,-7),(1,-8),(3,-20),(4,8)]],[R [(0,1),(1,1),(2,-1)],R [(0,1),(4,-1)]]],[[R [(0,-7),(1,-8),(3,-20),(4,8)]],[R [(0,-7),(4,1)]],[R [(6,-1),(19,-1)]],[R [(6,-1),(19,-1),(21,4)],R [(6,1),(19,1),(21,-4)]]],[[R [(0,5),(4,-1)]],[R [(0,-3),(4,1)]],[R [(0,4),(1,-1)]],[R [(0,-2),(1,1)]],[R [(0,1),(3,-1)]],[R [(0,1),(3,1)]],[R [(0,5),(2,-1)]],[R [(0,-3),(2,1)]],[R [(0,1),(9,-1)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]]]) ?_ (D' 1 [S 6 (-1) (L 0x403101c4011020800) (D' 5 [S 3 (-1) (S 12 (-1) (S 19 0 (L 0x10124604380260078004c002c1048040) (S 20 0 (L 0x10044232001000) (S 11 1 (L 0x1256d852481f6c941116cf0510db67d00ddd7300d66690192b6c4089036d14214bd705004001c01b4508dd5e903495b60500a5eb8140) (D' 3 [L 0x101c400,S 2 (-1) (SLin [(1,1),(3,1),(4,-2),(5,1)] 2 (L 0x1a11dc0cd020804568104400d000b840) (S 18 1 Wh (S 12 (-2) (S 16 1 (L 0x802101c400101480210488002001000) (SLin [(1,2),(3,5),(4,-2)] (-1) (L 0x812101c40810004034001000) (D' 8 [S 3 (-4) (S 12 (-3) (L 0x1827585053f245140ba5c240e923750029985414b7c3314330005f9410865c08414759b69414951be50c5d2e1140) (S 11 4 (L 0x201080220404045005000) (L 0x42b321416a61705045d2e1142db67c400ddd710525dd655045d8ead4140007f701081056b351dc52801432e9708500bb1d5940))) (L 0x5878107111a605053c609144a48dd400a661502b0f0308b7c3314330008bd010d2c3c0400cd41f941505eb65097eaa900),L 0x1040400,S 3 (-4) (S 12 (-3) (L 0x4fc914502e970903a48dd400a6615052df0cc50cc0017e504012546f94765c08414759b69416179165085d2e1140) (S 11 4 (L 0x201080220404035005000) (L 0x1a985c141174b8450b6d9f1003775c414977595411763ab5050001fdc0401c52801471056b351e07db21422e9708500bb1d5940))) (L 0x58781094f182451292375002998540ac3c0c22df0cc50cc0022f40401417ad94c2c3c0400cd41f9416179165057eaa900)]))) (L 0x31c8ed9451a6620a604566f2b181e45a42508b2444d40b43eb4171c4dd143d003367199406e9fb251c8e0bc94218e476c600722d21180)))) (L 0x207db2518db67d00ddd73173aa0901265c24044007f7030067f899411695a41132e11002f6de4006a617140)])))) (L 0x4121000800)) (L 0x289d1e94184f9cc51044906d404553341117c7914069f7040d40027d304032af8b941cc82a402d7ca6140),L 0x1004401]),D' 5 [S 13 0 (L 0x40e1004800) (S 14 0 (L 0x102840f2001000) (S 20 (-2) (S 4 5 (L 0x14132807161068061e104402501008040) (S 14 1 (L 0x41d1001000) (D' 0 [L 0x41d4000400,S 13 4 Wm (S 14 2 Wp (S 3 4 (D' 2 [Wf,S 12 1 (L 0x99c5f9180a7430404aa93e69834ac938460d1ff82d401232a35110fdb6140fd9ebc50c5442c18e241e6717e41818b9fe35025649c2180) (S 16 0 (L 0x801200f401900920100504010044040) (D' 4 [L 0x2018101c80401410e000,S 4 12 (L 0xe63938511d469714181f6c8513b34ef142db67c400ddd7102731c9c508f504414340316a5f5001d9a778600731c9c1801f612050112f3a140) (S 13 6 Wj (L 0x876704048a16349861e520f4600e91e3d40ebb474110f4a6140c081ec50c444283146420ea2969180710787510f2907a180)),L 0x1018400,SLin [(1,2),(3,5),(4,-2)] (-2) (L 0x1035000) (S 1 1 (L 0x82080014041000800) (S 11 0 (L 0x10084121000800) (S 11 1 (S 18 (-9) (S 13 6 (L 0x140b803540f1000c02a0004040) (L 0x807200880c50104024005000)) (L 0x147ff3860505163142e940a850440fb641841870d206086db3e143a3ff9c509f415b1422834c40200cc30d1400c3869018028ffe70601bbae103506984020a2c6140)) (L 0x33fc6100fee030503ed9142122ef8511b6cf9072e763400861fad412028cff181418c0704086eeb901579d3050c3f5940))))])),L 0xe03040497018544438108b0422e100c00,L 0xa031409501bc0428109904232100c00]) (S 20 (-5) (S 13 6 (L 0x80c1009004300440630288008002000) (S 14 3 Wc (S 12 2 (D' 2 [L 0x101c400,L 0x58ca81180678b04046998829832a4b7c460cb2444d40b43eb4110eb9614083651c50f402449aa42d632a041805496f8860159bcad40,L 0xe03040402e108b0457018544b3810160415c100c00,L 0xa031400321099045501bc0b28103204164100c00]) (S 18 (-13) (S 20 (-7) (S 14 4 (L 0x50452011a807161068061e10440e501020040) (S 3 7 (D' 2 [L 0x102c400,L 0x54a3d85007f7010181f6c8509c2c7104db67c400ddd7104266c3c5005b535143404854a3d8180929e2450063565540,L 0x3008301d408c03c60428000400,L 0x5050f020504f2810c400]) (S 12 3 (L 0x4221000800) (SLin [(1,2),(3,5),(4,-2)] (-2) (L 0x1049000) (S 13 10 (L 0x17e5040585e459424fc91450a750c101a48dd400a6615041b9f8050049453143304d253c494125d9365004ea18140) (S 14 5 (L 0x10284222001000) (L 0x9d4304009f4c101a2747a50a13e7314411241b501154cd0413d400500e2f55143504ce29f79414c2f9a5049d430140))))))) (L 0x879a514216e1ba50c71de5141207db250a69449013c5246508db67d00ddd730843cd2942f504440c402cf10331e29231402dc3745021e694140)) (S 1 0 (L 0xbd826a18153853a4600bfdfbe18126954366087e53b51844122cd50041dbd544122f50c6104c422d3d4652c53853a41c15ec1350600bd232e180) (S 6 0 (L 0x40910184101000800) (S 16 0 (L 0x42d1000800) (L 0x74f3d718179355e5085b2497181269543660843d9c99813197ff2609048b35401076f550ba79eb942122f50c60c4c422567e45318cbff9180f26abc508e9e7ae180)))))))) (L 0x40578598618c8151604aa93e69821add0816111ff82d401232a350a02bc2d41fd3e3b501115d65431510a9f90d0855aa08e601015e16180)))),L 0x4405214a3e05a2504dd892018471217f5007262dd43880a44047e563118321102451f1019140e2509101481407d362a504fc8b94180]))) (S 3 1 (S 1 0 (L 0x20181004804114102000) (S 11 0 (S 16 0 (L 0x202840910184061005000) (S 18 (-3) (L 0x40510024005001100c40418006000) (L 0x4012000410100840580044012004800))) (S 16 0 (L 0x2028409100840010084072001000) (D' 4 [L 0x100040a2004400,S 18 (-2) (D' 2 [L 0x1416450411013003281008040,S 3 0 (L 0x4065009400200010004040) (S 4 4 (L 0x2000411104100010008011000800) (S 13 2 Wk (S 14 1 (L 0x102841b2001000) (L 0x41ebd41804fa60404513a3d1872248365022a99905531eec505180ef141a0187c30671818c07785061bc51014498ab50d07af50180)))),L 0x1800c044c079016000200700118100400,L 0x50591411bc0328100400]) (S 11 1 (L 0x4012000410100840580044042000800) (S 12 0 (SLin [(1,2),(3,5),(4,-2)] 4 (S 3 0 (D' 2 [L 0x41a402c400,S 16 1 (L 0x801200f401900320128504010004040) (S 3 (-1) (L 0x40684045400c8011006800) (D' 8 [L 0xfee030b3fc6101122ef8511b6cf9001bbae4105d2efd42754c940480733f00413aa649038c07040ccff13142,S 20 0 (L 0x1008401108c8052011000) (L 0x401980d2044803300ec0220004040),Wd])),L 0x2211581488125c005000800,L 0x1185a118225400f000800]) (L 0x1008411100040d20008011001000)) (S 1 4 (L 0x7f7030467f8994067f8c4046a61714436d9f403775cc56007d40f90110307a81f1411180e0503f856900) (S 6 2 (L 0x409101840e1000800) (S 16 1 (L 0x42b1000800) (S 1 7 (L 0x881c914411830250467f8994067f8c406653290436d9f403775cc211039250bd411103103846038142440e485004652b940) (D' 2 [We,D' 8 [L 0xdf041022d7cd4504fe91914417ff59501843850467e4ca500d344903704baa649001ea188506d7cc2942,S 11 3 (L 0x10084131010800) (L 0x7f703099fe31019177c410db67d00ddd7317cf1d90113ce30441210dbf6501180e10119fe265049e70c0),L 0x41a4044400],L 0x1ae1a01421b6a0e307046a350a8dc42e47e28602ecb5a144e4776150301d07fd83d8108497eff58b4b1310861057b9c0580,L 0x35c34014236d41c60704b3846d01c45c8fc506005d96b4184327d5c36005abe73f5c31b020901762018b7f67bfc61057b9c0580])))))) (L 0x4141018800))),L 0x41a4014400,S 20 (-1) (S 13 2 (L 0x5042141308049c0030021410440518100a041501010040) (S 14 1 (L 0x10284182001000) (D' 0 [L 0x4234000400,D' 2 [Wa,L 0x4fa60141513a3d06085a4411448920d85145417111801142e5c60ca0466a983cc60c8aa661433ae22986004113d5d80,L 0xe0304049701854452e110e0422c100c00,L 0xa031409501bc0532110a04264100c00],L 0x220290529bb9c85416ec490060c41e41dd80e242fe510440521413f2b18860d08401228f850448a07118739316e5022029014020f20ee605fc6030d80]))) (D' 7 [S 13 2 Wb (S 14 1 Wc (D' 0 [L 0x4244000400,D' 2 [Wa,L 0x4fa60141513a3d06085a4411448920d85145417111801142e5c60ca0466a983cc60c8aa661443ae22986004113d5d80,L 0x112c981421183c1f47044592d30dc41d917b6616da8a854078aa20760e2842157027761dde57994424abb146004136ee580,L 0x23383414223eaf3c67047599b6d1c43ca2ec56149b8a4dd80e7f91f560c46c823d1822f61fd4f2b5443df831e6004136ee580],D' 8 [D' 2 [L 0x101c400,L 0x9f4c10212b201504b5d5b14411241b51532455144501e07601024553340772eed048fc27950857846140,L 0x9f4c1022f837150635e9c14411241b5193245514350084c2e314745533404794c2d4472f109508b563100,L 0x1dde4102688fff50463bb59184336c5151b96cff143f008fb36f147cff994054e6ad54417ecd6f608b563100],L 0x1000402,L 0x4021000402]])),L 0x41a401c400,S 11 1 (L 0x100840d1000800) (S 12 0 (SLin [(1,2),(3,5),(4,-2)] 4 (S 6 2 Wq (S 11 2 (S 16 1 (L 0x42b1004800) (S 20 0 (S 4 4 (L 0x14108505a14104409c014a040501008040) (D' 2 [Wa,S 13 2 (L 0x4211004800) (L 0xc2fa4c50474389b18421cd6a860503ed90186207e860601b6cf8143149ee5c6086c7e73181380eb4504804a1bbae0500c2fa4c181701d68510e8713618282474950103f430180),L 0xc1c100900410100400,L 0x300900420100400])) (L 0x42b86cc605d07c2f18311670b66027f68e81826fb013e61af234a5435b6bbc460ae82ade1828566cdc600dc42bb4bb15051670b61852fa93151842b366e1c0e83e17860042b86cc1c0))) (D' 2 [L 0x41a4034400,S 3 (-1) (L 0x7f70040447ad22180e926985054383514436d9f05189a7bb141ce6554504404addd704186732aa18056293b50050bca7180) (S 16 1 (L 0x42b100c800) (D' 8 [L 0x2fca04089bf52141368ce85105246e94552f45d50a3b4ed0160294cc29019bd004104769d9401a415050e6fd39142,S 20 0 (L 0x489f2718241de7fc61224155142850ef050463287d18413b652460c5f6d6c184580d870605704a4fb94451ac06c381801a11a5b6060ef3fe181b281d08605227c9c180) (L 0x8e29d851b74d711421136880618db67c1434714ec513d41101411012b775c10482d4cc5047a8220180589c3550230400142f472a05048e29d8180),L 0x41a4048400])),L 0x10100404202040b401290002004400,L 0x80523000c06801290016000400]))) (S 6 2 (L 0x67f8994067f8c404a66f7d4436d9f413c0e0d01dddd3079c99d011003a104d09ddd7308739339411180e0500781c1940) (S 11 2 (L 0x3e0bcd0119fe265019fe3101b94d9410db67d03f03834087b938d42f949f40040addd7310460381401e07065007ca4f940) (S 6 3 (D' 8 [L 0xaf73c4504b757ea1845c8fc5513d37d10119d772c60c6c401dd24405618fe5471765ad511dc1ef1421e9be8504af7380982,S 16 1 (L 0x42b1014800) (L 0x42c100c800),Wd]) (D' 2 [We,S 1 7 (L 0x4294ac5059fe2614019fe3051b6d9f1034096ec508f50441434028ddd71041c38fc50a04b76140a72a140064436140) (L 0xdf04101b5f30a500b5f351413fa4645105ffd6545ca09301a99f4d43702984385081ea188501d7114d40),L 0x1ae1a01421b6a0e307046a350a8dc42e47e2861791dd8540c0741ff60f604212ceab561eecb5a144495762860c57b9c0580,L 0x11ebc01421246b420707bd6cf01841eda9706144351d058078fdeff60e404215be75061df323c144295021460dd3dead40]))))) (L 0x414101c800)),L 0x4eb261c6056b63a31832b101ce6029438f01826790a7661abb5ab54354c5a54610c33f631813310a80d83541ac4073860d867ec6180b5b1d18600b0c7554013ac9870702da6f6e180,SLin [(1,2),(3,5),(4,-2)] 4 (L 0x1faab9146bf7ea6504416151405120c250441ce8944a48dd40cfd55c9422df0cc50cc0a299854007eaae41801609645600ad5cd540) (S 10 0 (L 0x35c341012cd1bf6602809741412ce11b4611723f154a1b10b7774c71765ad504990b89401cd7932600675dcb180) (S 11 1 (L 0x811200880580054061005000) (S 6 2 (L 0x409100c40210344002000800) (L 0xa561d06b98ee40481f6c942121465510db67d03883f740bd411103102b775cc0a561c4006a53e940bab9340b9c99d00)))),D' 2 [L 0x41a4020400,L 0x49acc1414a25ce5011a013b1867ed7fb5152dda41401eb234460c94421ad97b51c80404d418aaf638603d8054d40,L 0x1ba4ea1405f94040861791618118e5bd5610a48dd146a428a95044e6a1d41c008686b25411ba4ea060c9cd43941a6614408699f5d40,L 0x17e5040985e459414fc914512923750620e677507429550130053d07b940836c54146852a941299854093a78d00],D' 8 [D' 2 [L 0x41a4030400,L 0x7f7010131468d50067f8c146db67c414f5044144400867e01073775c404ab6fc14136b20b50bf858100,L 0xbf28101658a64501759f214147c17d5105246e9465be19850d80216daa851d4cc29016204a3510d9aa100,L 0xbf2810177ade45012d11214133eaa95105246e9465be19850d802191f1851d4cc29016ba77f510488e100],D' 2 [Wa,L 0xdf041022d7cd45185ffd654522447850123b5914370085449e547610e14064fb92141b5f30a50663c3d00,L 0xbf281025d67c85005b6aa14043f2615105246e9465be19850d80a5330a405974efd41658a64504d9aa100,L 0x5f9401426179160602ac351d403e82e426129237414559c26b500a1529558330128a661414111462fe60c9bf4e540],L 0x41a4028400],SLin [(1,2),(3,5),(4,-2)] 4 (S 6 2 (L 0x140580008043024c0a2011850411002c00) (S 16 1 (L 0x4291000800) (S 11 1 (L 0x201040d100840210344024000800) (S 18 (-2) (S 4 4 (L 0x14157000c008504110346040281008040) (S 13 2 (L 0x41f1000800) (D' 2 [Wg,L 0xc2fa4c50474389b18421cd6a860503ed90186207e860601b6cf8143149ee5c6086c7e73181380eb4504804a1bbae0500c2fa4c1833a1c4d8601c075a14240fd0c0602091d2540,L 0x4042020414400080310104400,L 0x301500420104400]))) (S 20 0 (L 0x1008401109c8012001000) (D' 2 [We,D' 8 [L 0x21ef010219fe30504777fc144db67c40d9f801013792d55096b8ed014028ddd7103cfc00406d71d9021180e05059fe26142,S 3 (-1) (L 0x1fdc04098ae84146db67c41521e95001ddff05046b65ed414028ddd710535b2f65086a6171411f3cb8506d756c140) (L 0x10863286064680c4194d48c60881f6c818636d9f050e11e99142f5044050c404addd7040915bd5141123404090863281804942d750c475ac140),L 0x41a4044400],L 0x80310100404202040b40121001400c400,L 0x80523000c06801210026008400])))))) (S 11 1 (L 0x811200880580054061001000) (S 12 0 (S 1 4 (L 0x7f7030467f8994067f8c4046a61714436d9f41b7774c1e726740440addd7308460381401ce4ce507c0e0d00) (S 6 2 (L 0x409101840f1000800) (S 16 1 (L 0x42c1000800) (S 1 7 (L 0x812dd94410a52b50467f8994067f8c4069ca850436d9f40c4096ed42f504440c40addd7308460381444096ec50042db5d40) (D' 2 [L 0x41a403c400,L 0xdf04101b5f30a500b5f351413fa4645105ffd6545ca09301a99f4d437029843850875c4535007a862140,L 0x1ae1a01421b6a0e307046a350a8dc42e47e2861791dd8540c0741ff60f604212ceab561eecb5a142495762861857b9c0580,L 0x11ebc01421246b420707bd6cf01841eda9706144351d058078fdeff60e404215be75061df323c1422950214619d3dead40]))))) (L 0x4141020800))),SLin [(1,2),(3,5),(4,-2)] (-2) (L 0x1029000) (S 2 3 (SLin [(1,2),(3,5),(4,-2)] 4 (S 6 2 Wq (S 16 1 (L 0x42b1000800) (S 11 1 (L 0x201040d1008402103c4024000800) (S 18 (-2) (S 4 4 (L 0x5054c00300940c1011800a002000) (S 13 2 (L 0x4211000800) (D' 2 [Wg,L 0xfcd3c404fd02f1443951f850607db21463346905109e1bf1422dad2c507e4f91014028ddd71003f34f05036d9f1047e81785007c9f2142668d2050042da7540,L 0x4042020416400080310104400,L 0x301d00420104400]))) (S 20 0 (L 0x100840110a48012001000) (D' 2 [Wd,L 0x3b4fc10616bd5850491299001e390c5049370108769f840bd411103102b775cc136d9f40895bd1043b4fc05010e0a500,L 0x80310100404202040b40129001400c400,L 0x80523000c06801290026008400])))))) (S 11 1 (L 0x811200880580054081001000) (S 12 0 (S 1 4 (L 0x7f7030467f8994067f8c4046a61714b44b7c406c132101102b775cc136d9f40846038140160990506e579100) (S 6 2 (L 0x40910184111000800) (S 16 1 (L 0x42e1000800) (D' 2 [Wd,L 0x65c0e144d378c40467f8994067f8c4065c20c8cb81c40bd411103102b775cc136d9f4090dea10432e070500d493900,L 0x2fca010230bc8b0604bcd012d8a1962995005588f1d831810891ee154714cc28505491ba1427632085149bf4e540,L 0x35c34014236d41c60704b3846d01ca327d5c36005abe73f5c31b020912a3f81871765ad0605723f141826e39e7c61457b9c0580])))) (L 0x4141028800)))) (D' 8 [D' 2 [We,L 0x1fdc0c1a7f4c4019fe310cf504441040267e031f775cc136d9f406adbf101f7eda408fe16100,L 0x9f4c101549dfe5013759f1412ee36c52d3245514350084c2e31474553340444906d415e9704510b563100,L 0x1fdc0102207db206045455db58a1deb795035c631d4310108e411b547ddd70404db67c141582e535133fc4d00],D' 2 [Wa,L 0x21d9c1026e784c53319b9100f7eda050c444244e14851faed1d013a478f5046b85171811b9e086605609c100,L 0x9f4c1024dd67c504aa5fd94411241b501154cd054c915450d402130b8c52d8b89e941549dfe504b563100,L 0x9f4c0142a2747a0605947f7058411241b0601154cc14495995d5010cdef8d835010847458858b1fd9eff60d03ed7d40],L 0x41a4030400]))])])))) (S 12 0 Wm (S 16 0 (L 0xc8f8a9407079be5109df1b940139fd050881f6c94139b626510db67d00ddd730c7c772940f50444104049df1b850323e2a14025463650783cdf140) (L 0x2ac34e50531f2b94467e19c50585e45942142916512923750029985408ee7ff941eea0300b408b1433016ac34e140dbc9d250663e57140)))))),S 16 0 (L 0x204880110184021001000) (S 12 0 (S 18 (-3) (S 4 4 (L 0x2007100700f8010604010102000) (D' 4 [L 0x40114150a0418002000,L 0x201040d1028400400c800,Wa,S 13 2 (L 0x4141004800) (S 14 1 Wp (L 0x1005061431a1e2c8600b7e9314138dbf7860660103d4124dd6ac60d7ff59143200a0c5046b31dc1841c10cb2280118080283050126eb56182184384505a1e2c8180))])) (S 20 (-1) (L 0x100840110708012001000) (S 14 0 (L 0x4191015000) (D' 4 [L 0x1004800101441420008018000400,L 0x201040d10284004010800,L 0x41e4000400,D' 7 [L 0x51a4f51861f9cbbe60503ed901817bb2cf515b6cf8143a349ea5044d9878180b3a6a050c80432afc19660d4693d41811bbae0500b69de8180,L 0x41e4004400,L 0x1fdc0c119fe265019fe310046038414db67d057888b401f1ee503100c6a617145ddd730049fad540,L 0x24d216c615bb5c8140383a02260903ed901806e9221515b6cf814312690b66087a82201832010c8b1eb298393485b06006ed7201801bbae0501b6cf8140,L 0x223d99146d16d1650840fb641801ac24d5146db3e143447b325052340c07a395050e0039047ae50c88f6641816eeb84006ffa6140,L 0x17e50101a3f42050387c0e140470155514a48dd145a461585004d876143c00c4fc914185a66144005c7989180,L 0x5f941014dfa725004dfa9140d20a8402b779504a48dd400a6615052df0cc50cc031b3544190cdf6d40,L 0x201500030148071028c01400600010105000,L 0x4112214591a2006398f142207db2500e3ff9098224440bd411103100c49d8614341122050091a0c0ddd7300db67d00]])))) (S 14 1 (L 0x587eea182936d48506dbdc5141185e45860461569542233839c608a48dd140a661440ac3f75141b7c3305130038e267c500b0fdd41804670738600936d48180) (D' 0 [L 0x41c4000400,D' 6 [S 13 4 (L 0x4141004800) (S 14 2 Wp (L 0xab45a40d9fe31005d99d40481f6c94736d9f403775cc12a2201568b501f5044410403153e2f50055a2d1434603840467f8c140)),Wa,L 0x3ba691149278592a60648d68418112f21a3617db52e1403e64785085979d99813f711d86015e0521434810d853c9e983351a300600774d22180,S 13 4 (L 0x4141008800) (S 14 2 Wo (S 21 (-2) (L 0x2ba7dc50c92701e183be14805032e985941513a3d0606c4de2d458920d85008aa66142e364725049922a81842810cd11a7b98049380f060d5d3ee1422f85200600574fb8180) (L 0x25b36d1482df26b060067b5e09819a550d8604514195d851048b34601076f514110f6e4860388d2394148bd430611304370306c26144b66da181b7c9ac06012d9b68180)))],L 0x3fb80c17bcd74033fc61008c07040055b7e1446db3e4006eeb9041ea0885108031fc2c050cb0fdd540])))]]) [R [(0,3002491),(1,2257060),(2,1742940),(3,5735520),(4,-3997670),(5,-32624),(8,56791),(9,224671),(10,-1003588),(17,2129330)],R [(1,1),(10,-1),(11,-2)],R [(1,-1),(10,1),(11,2)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(0,-1),(2,-1)],R [(0,-8),(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(19,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(19,2)],R [(4,-1)]] ?_ (by decide +kernel)
 · intro _ e;simp only[List.mem_cons,List.not_mem_nil,or_false] at e
   rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · rcases O with h|h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases P with ⟨j,c⟩|⟨j,c⟩
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[j]),V (by simp only[lA,kY];linarith only[c]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[j]),V (by simp only[lA,kY];linarith only[c]),trivial⟩
   · rcases T with h|h|h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases U with h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases W with h|h|h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases F with h|⟨j,c⟩
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[j]),V (by simp only[lA,kY];linarith only[c]),trivial⟩
   · rcases wa with h|h|h|⟨j,c⟩
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[j]),V (by simp only[lA,kY];linarith only[c]),trivial⟩
   · rcases wb with h|h|h|h|h|h|h|h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases hq with ⟨c,h2⟩|⟨c,h2⟩|⟨c,h2⟩
     · exact⟨_,.head _,V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),trivial⟩
 · (refine⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only[lA,kY])
   · linarith only[B]
   · linarith only[f3.1]
   · linarith only[f3.2]
   · linarith only[f4.1]
   · linarith only[f4.2]
   · linarith only[f5]
   · linarith only[f6.1]
   · linarith only[f6.2]
   · linarith only[f7]
   · linarith only[f8]
   · linarith only[f9]
   · linarith only[C]
   · linarith only[k.1]
   · linarith only[k.2]
   · linarith only[p.1]
   · linarith only[p.2]
   · linarith only[D]
   · linarith only[J]
   · linarith only[M]
   · linarith only[N]
   · linarith only[q.1]
   · linarith only[q.2]
   · linarith only[r.1]
   · linarith only[r.2]
   · linarith only[u.1]
   · linarith only[u.2]
   · linarith only[v.1]
   · linarith only[v.2]
   · linarith only[w.1]
   · linarith only[w.2]
   · linarith only[x.1]
   · linarith only[x.2]
   · linarith only[n]
private lemma wz {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (W:3 ≤ l/\l ≤ 4):
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32624*(y)-1703462*(τ)+2129330*((BG 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have wa:=s.intt
 have mh:=s.mid oQ
 have w:=s.node oQ
 obtain⟨d,F,wc,mi,tr,wb⟩:=s.d rfl
 have f:=s.fl W.2
 have az:=f.az oT
 have sz:=f.sz oT
 have rz:=f.rz oT
 have U:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have hp:=s.umi
 have f4:0 ≤ (a%2)/\0 ≤ 1-(a%2):= by omega
 have f5:0 ≤ a-(a%2):= by clear*-ha;omega
 have f6:0 ≤ 2*t-a-H-y/\0 ≤ -(2*t-a-H-y):= by clear*-wa;omega
 have f7:0 ≤ a:= by clear*-ha;omega
 have f9:0 ≤ i:= by clear*-hn;omega
 have z:0 ≤ m:= by clear*-mn;omega
 have j:0 ≤ τ-2*(τ/2)/\0 ≤ -(τ-2*(τ/2)):= by clear*-dv;omega
 have n:0 ≤ (ρ)-2*(ρ/2)/\0 ≤ 1-(ρ)+2*(ρ/2):= by omega
 have A:0 ≤ H:= by clear*-mh;omega
 have B:0 ≤ (8*a+20*ρ-8*τ):= by clear*-d;omega
 have C:0 ≤ (BG 4 τ):= by unfold BG;split_ifs <;> omega
 have D:0 ≤ (BG 4 τ)-τ+4:= by unfold BG;split_ifs <;> omega
 have J:0 ≤ 7-τ\/0 ≤ τ-9\/0 ≤ (BG 4 τ)-τ:= by unfold BG;split_ifs <;> omega
 have o:0 ≤ y/\0 ≤ 1-y:= by clear*-w;split_ifs at w <;> omega
 have M:0 ≤ -τ/\0 ≤ -y\/0 ≤ τ-1/\0 ≤ y-1:= by clear*-w;split_ifs at w <;> omega
 have N:0 ≤ -τ\/0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5:= by clear*-hp;omega
 have O:0 ≤ τ-1\/0 ≤ (8*a+20*ρ-8*τ)-a+0:= by clear*-F;omega
 have P:0 ≤ -a/\0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0)\/0 ≤ a-1/\0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1/\0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0):= by split_ifs <;> omega
 have T:0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0):= by split_ifs <;> omega
 have p:0 ≤ τ-4*(τ/4)/\0 ≤ -(τ-4*(τ/4)):= by clear*-dv;omega
 have q:0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):= by clear*-az;omega
 have r:0 ≤ t-2*(t/2)/\0 ≤ -(t-2*(t/2)):= by clear*-sz;omega
 have u:0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):= by clear*-U;omega
 have k:0 ≤ τ:= by exact s.ht
 have hq:τ%8=0/\BG 4 τ=τ\/4≤τ/\BG 4 τ=τ-4∨τ<4/\BG 4 τ=0:=by have hh:=s.ht;clear*-hh;unfold BG;split_ifs<;>omega
 by_contra! e
 have x:0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32624*(y)-1703462*(τ)+2129330*((BG 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0):= by clear*-e;omega
 refine aUx (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(BG 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) ≤ a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]],[[R [(4,1)]],[R [(0,4),(1,-4),(2,-4),(3,-20),(4,8)]],[R [(0,-3),(1,-7),(2,3),(3,-20),(4,24)]],[R [(0,-5),(1,-5),(3,-20),(4,40)]]],[[R [(0,1),(4,-1)]],[R [(1,-7),(3,-20),(4,8)]]],[[R [(1,1)],R [(22,1)]],[R [(0,1),(1,-1)],R [(0,1),(22,-1)],R [(0,-1),(22,1)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]]]) ?_ (D' 4 [D' 1 [L 0x81f6c940460384006a61714436d9f403775cc3f5044408400452f0403f8581007f7030067f89940,D' 2 [Wa,S 13 0 (L 0x40d1004800) (S 14 0 (L 0x102c40e2001000) (S 16 0 (L 0x202c40610044061011000) (S 3 1 (L 0x2005103e004201045040) (S 12 0 Wn (SLin [(1,1),(3,1),(4,-2),(5,1)] (-6) (S 4 4 (L 0x40810144011000800) (S 13 2 Wm (S 14 1 (L 0x102c4152001000) (L 0x19f0be143cff18404d381714140fb645061b285056db3e4006eeb90133e17c5047a822142200229781005255005094f3cc2cf85f0514cff18140)))) (L 0xc01d4851642f8014181f6c851f6d9f1003775c405803a91413d4110509000114bc050132463142294b3408600ea4180fbc1e8504bac67140)))))),L 0x678b04086998829801e65425006a4d5b9842c9113502d0fad03c7137450b400383630502cfd1294155f17250069f65940,L 0xd70d0408db50719805ba852500b3846d1845c8fc55005d96b54319d772c6086c4074bf5050057531798191e4be50069f65940]],D' 1 [S 6 0 (L 0x40310204061008800) (D' 3 [Wg,S 16 0 Wi (SLin [(1,1),(3,1),(4,-2),(5,1)] 2 (L 0x3376a252185e45941360dc351292375002998540466ed45422df0cc504c00cf8d04094df35007130925078e9650066ed4450058075140) (D' 5 [S 18 1 (L 0x41f1010800) (L 0x6afc5146ce5d9c504566f2b1842c9113502d0fad04c713745074003836305094a9b81423513bc504c5bc7141d8046e508d5f8a140),L 0x1018400,S 18 1 (L 0x41f100c800) (L 0x6afc5148159bcac610b2444d40b43eb4131c4dd141d000e0d8c14252a6e05036011b9413513bc504c5bc71411a6620a604d5f8a140)]))]),D' 2 [Wa,S 13 0 (L 0x40e1004800) (S 14 0 (L 0x102c40f2001000) (S 18 (-3) (S 3 1 (S 4 5 (L 0x802041180104040c002000) (L 0x27d3040689d1e941341c741444906d404553340f4acc1003f6624505400159eb051084f9cd431246ea860255db3140)) (S 13 2 (L 0x40c203040010108001001000) (S 14 1 (L 0x102c4132001000) (D' 0 [L 0x41f4000400,S 13 4 (L 0x4161000800) (S 14 2 (L 0x102c4162001000) (S 3 4 (L 0x67fb31417f7030481f6c9412a09314db67d00ddd730da2001008c844404400452f0411a985d0867fb30500c2f88140) (S 16 0 (L 0x202c40810184001031000) (S 13 6 (L 0x7cb9e1451016ac50481f6c94567ff4404db67d00ddd7307e5cf1017d848401ddff101100114bc1042c04842481fb01403e5cf05033ffa100) (S 14 3 (L 0x102c41a2001000) (L 0x2ec0210367f8c40595dd101207db2508cfde10436d9f403775cc15d804406c5f010043884404400452f0411180e10a17601050467f8c140)))))),L 0x7f70304e4e010067f8c40645df10436d9f403775cc3f5044408400452f040467e01024603841859aa9940])))) (S 12 0 (S 3 0 (L 0x7f703048a919001e536c502d274c536d9f403775cc3233604034739101100114bc1046a617410ee46c140) (S 6 2 (L 0x801c5047401d0011004804128106000) (S 16 1 Wh (L 0x4abb6618126b73850f00a61141103ed90604c0585051b6cf8501bbae1019576cc509ea08814180008a5e0144fd30540935b9c14111cd3d06049576cc180)))) (S 16 0 (L 0x202c40810184001019000) (S 20 (-1) (L 0x100840110788012001000) (L 0xf71441475e25e85049883a9403b582c50498f0e14193746c50a9237500299854047b8a21422df0cc504c00cf8d0410aaa5503126e8d8607dc510140)))))),L 0x37c1040b8dbf794074895400400d5758417ff59501843850313612f5015f42b541700079124143bf9c265005d63cd40,L 0x27d3040a89d1e940e18c740213e7314411241b501154cd03148367500e037b5415000567ac143771362501f214500]]]) [R [(0,1),(1,2257060),(2,1742940),(3,5735520),(4,-3997670),(5,-32624),(8,56791),(9,224671),(10,-1003588),(17,2129330),(22,-283376)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(2,-1)],R [(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(0,-1),(22,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(4,-1)]] ?_ (by decide +kernel)
 · intro _ c;simp only[List.mem_cons,List.not_mem_nil,or_false] at c
   rcases c with rfl | rfl | rfl | rfl | rfl | rfl
   · rcases J with h|h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases M with ⟨g,b⟩|⟨g,b⟩
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[g]),V (by simp only[lA,kY];linarith only[b]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[g]),V (by simp only[lA,kY];linarith only[b]),trivial⟩
   · rcases N with h|h|h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases O with h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases P with ⟨g,b⟩|⟨g,b,v⟩
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[g]),V (by simp only[lA,kY];linarith only[b]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[g]),V (by simp only[lA,kY];linarith only[b]),V (by simp only[lA,kY];linarith only[v]),trivial⟩
   · rcases hq with ⟨b,v⟩|⟨b,v⟩|⟨b,v⟩
     · exact⟨_,.head _,V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),trivial⟩
 · (refine⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only[lA,kY])
   · linarith only[x]
   · linarith only[f4.1]
   · linarith only[f4.2]
   · linarith only[f5]
   · linarith only[f6.1]
   · linarith only[f6.2]
   · linarith only[f7]
   · linarith only[f9]
   · linarith only[z]
   · linarith only[j.1]
   · linarith only[j.2]
   · linarith only[n.1]
   · linarith only[n.2]
   · linarith only[A]
   · linarith only[B]
   · linarith only[C]
   · linarith only[D]
   · linarith only[o.1]
   · linarith only[o.2]
   · linarith only[T]
   · linarith only[p.1]
   · linarith only[p.2]
   · linarith only[q.1]
   · linarith only[q.2]
   · linarith only[r.1]
   · linarith only[r.2]
   · linarith only[u.1]
   · linarith only[u.2]
   · linarith only[k]
private lemma wA {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (T:(4:ℤ)∣τ)
 (N:3 ≤ l/\l ≤ 4):
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32624*(y)-1703462*(τ)+2129330*((BG 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have P:=s.intt
 have mh:=s.mid oQ
 have r:=s.node oQ
 obtain⟨d,O,tr⟩:=s.tri rfl
 have f:=s.fl N.2
 have az:=f.az oT
 have sz:=f.sz oT
 have rz:=f.rz oT
 have M:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have U:0 ≤ (a%2)/\0 ≤ 1-(a%2):= by omega
 have F:0 ≤ a-(a%2):= by clear*-ha;omega
 have W:0 ≤ 2*t-a-H-y/\0 ≤ -(2*t-a-H-y):= by clear*-P;omega
 have f8:0 ≤ τ:= by clear*-ht;omega
 have f9:0 ≤ i:= by clear*-hn;omega
 have v:0 ≤ m:= by clear*-mn;omega
 have e:0 ≤ τ-2*(τ/2)/\0 ≤ -(τ-2*(τ/2)):= by clear*-T;omega
 have w:0 ≤ H:= by clear*-mh;omega
 have x:0 ≤ (8*a+20*ρ-8*τ)-16:= by clear*-d;omega
 have z:0 ≤ (BG 4 τ):= by unfold BG;split_ifs <;> omega
 have A:0 ≤ (BG 4 τ)-τ+4:= by unfold BG;split_ifs <;> omega
 have B:0 ≤ 7-τ\/0 ≤ τ-9\/0 ≤ (BG 4 τ)-τ:= by unfold BG;split_ifs <;> omega
 have j:0 ≤ y/\0 ≤ 1-y:= by clear*-r;split_ifs at r <;> omega
 have C:0 ≤ -τ/\0 ≤ -y\/0 ≤ τ-1/\0 ≤ y-1:= by clear*-r;split_ifs at r <;> omega
 have k:0 ≤ a-1/\0 ≤ -(a-1):= by clear*-O;omega
 have n:0 ≤ τ-4*(τ/4)/\0 ≤ -(τ-4*(τ/4)):= by clear*-T;omega
 have o:0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):= by clear*-az;omega
 have p:0 ≤ t-2*(t/2)/\0 ≤ -(t-2*(t/2)):= by clear*-sz;omega
 have q:0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):= by clear*-M;omega
 have g:0 ≤ τ:= by exact s.ht
 by_contra! c
 have u:0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32624*(y)-1703462*(τ)+2129330*((BG 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928):= by clear*-c;omega
 refine aUx (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(BG 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) ≤ a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)],R [(5,1)]],[R [(0,1),(4,-1)],R [(0,1),(5,-1)]]]]) ?_ (S 6 0 (L 0x401100c4061010800) (D' 1 [L 0x6819c41081f6c94046038400529f714236d9f403775cc15f08040bd4111011002f84010066ff040067f89940,S 13 0 (L 0x40c1000800) (S 14 0 (L 0x102840c2001000) (S 16 0 (L 0x4181010800) (S 20 (-1) (S 3 2 (L 0x4009004401440d400e000101004040) (S 4 5 (L 0x1008405104840320010001000800) (S 14 1 (L 0x41c1001000) (D' 0 [L 0x41c4000400,S 13 4 Wn (S 14 2 (L 0x10284142001000) (S 10 0 (L 0x2b1be450d9fe3100161f0e50458358941207db2505180e10050a6a408db67d00ddd73045637c944101558df214619fe30503d411100) (S 18 (-9) (S 3 5 (L 0x400d005103500c80004040) (L 0x16b688144219030504b9afc14140fb64505c8235007c3a8409b6cf9001bbae404b5b441421ea088504805b5b44052481f6f140)) (L 0xd4c2e14168a4c40443d9b1401f160c50486886141207db2505032050336d9f403775cc11a985c50bd4111011015a985c14643d9b05074526100)))),L 0x24470c17f703095b39100460384006a61714236d9f403775cc4f5044404408112a84046c433940])))) (L 0x726fa1411894d050c4f2069402c53d0504deced142207db2500bc8190336d9f403775cc11a985c50bd41110110113c81a1403129a0501c9be8140))))])) [R [(0,-3936927),(1,2257060),(2,1742940),(3,5735520),(4,-3997670),(5,-32624),(8,56791),(9,224671),(10,-1003588),(17,2129330)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(2,-1)],R [(0,16),(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(0,1),(1,-1)],R [(0,-1),(1,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(4,-1)]] ?_ (by decide +kernel)
 · intro _ b;simp only[List.mem_cons,List.not_mem_nil,or_false] at b
   rcases b with rfl | rfl
   · rcases B with h|h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases C with ⟨D,J⟩|⟨D,J⟩
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[D]),V (by simp only[lA,kY];linarith only[J]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[D]),V (by simp only[lA,kY];linarith only[J]),trivial⟩
 · (refine⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only[lA,kY])
   · linarith only[u]
   · linarith only[U.1]
   · linarith only[U.2]
   · linarith only[F]
   · linarith only[W.1]
   · linarith only[W.2]
   · linarith only[f8]
   · linarith only[f9]
   · linarith only[v]
   · linarith only[e.1]
   · linarith only[e.2]
   · linarith only[w]
   · linarith only[x]
   · linarith only[z]
   · linarith only[A]
   · linarith only[j.1]
   · linarith only[j.2]
   · linarith only[k.1]
   · linarith only[k.2]
   · linarith only[n.1]
   · linarith only[n.2]
   · linarith only[o.1]
   · linarith only[o.2]
   · linarith only[p.1]
   · linarith only[p.2]
   · linarith only[q.1]
   · linarith only[q.2]
   · linarith only[g]
private lemma wB {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (wb:3 ≤ l/\l ≤ 4):
 0  ≤  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32624*(y)-1703462*(τ)+2129330*((BG 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have wd:=s.intt
 have mh:=s.mid oQ
 have n:=s.uuO
 obtain⟨⟨yl,yh⟩,yu,d,we,c,wc,mi,wf,wg⟩:=s.out rfl
 obtain⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl wb.2
 have az:=f.az oT
 have sz:=f.sz oT
 have rz:=f.rz oT
 have W:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;omega
 have f3:0 ≤ (a%2)-a+2*(a/2)/\0 ≤ -((a%2)-a+2*(a/2)):= by omega
 have f4:0 ≤ (a%2)/\0 ≤ 1-(a%2):= by omega
 have f5:0 ≤ a-(a%2):= by clear*-ha;omega
 have f6:0 ≤ 2*t-a-H-y/\0 ≤ -(2*t-a-H-y):= by clear*-wd;omega
 have f7:0 ≤ a:= by clear*-ha;omega
 have f8:0 ≤ τ:= by clear*-ht;omega
 have f9:0 ≤ i:= by clear*-hn;omega
 have A:0 ≤ m:= by clear*-mn;omega
 have o:0 ≤ τ-2*(τ/2)/\0 ≤ -(τ-2*(τ/2)):= by clear*-dv;omega
 have q:0 ≤ (ρ)-2*(ρ/2)/\0 ≤ 1-(ρ)+2*(ρ/2):= by omega
 have B:0 ≤ H:= by clear*-mh;omega
 have C:0 ≤ (8*a+20*ρ-8*τ):= by clear*-d;omega
 have D:0 ≤ (BG 4 τ):= by unfold BG;split_ifs <;> omega
 have J:0 ≤ (BG 4 τ)-τ+4:= by unfold BG;split_ifs <;> omega
 have M:0 ≤ 7-τ\/0 ≤ τ-9\/0 ≤ (BG 4 τ)-τ:= by unfold BG;split_ifs <;> omega
 have r:0 ≤ y/\0 ≤ 1-y:= by clear*-yl yh;omega
 have N:0 ≤ -τ\/0 ≤ -y:= by clear*-yu;omega
 have O:0 ≤ (8*a+20*ρ-8*τ)-a+3*y\/0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H:= by clear*-c;omega
 have P:0 ≤ -τ\/0 ≤ (8*a+20*ρ-8*τ)-1\/0 ≤ H-a:= by clear*-wc d;omega
 have T:0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:= by clear*-n;omega
 have u:0 ≤ τ-4*(τ/4)/\0 ≤ -(τ-4*(τ/4)):= by clear*-dv;omega
 have v:0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):= by clear*-az;omega
 have w:0 ≤ t-2*(t/2)/\0 ≤ -(t-2*(t/2)):= by clear*-sz;omega
 have x:0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):= by clear*-W;omega
 have p:0 ≤ τ:= by exact s.ht
 have hq:τ%8=0/\BG 4 τ=τ\/4≤τ/\BG 4 τ=τ-4∨τ<4/\BG 4 τ=0:=by have hh:=s.ht;clear*-hh;unfold BG;split_ifs<;>omega
 have b:0 ≤ τ - 1\/0 ≤ ρ\/0 ≤ a + 3 * ρ\/(0 ≤ y/\0 ≤ -y/\0 ≤ 7 * a - 3 * H + 20 * ρ)\/(0 ≤ y - 1/\0 ≤ 1 - y/\0 ≤ 4 * a + 11 * ρ):= by
  by_cases wa:τ= 0
  · by_cases F:ρ < 0
    · have c:= (s.ext62 rfl).2 wa F;unfold ubQ.bNJ at c;rcases c with h|⟨e,g⟩|⟨e,g⟩
      · exact .inr (.inr (.inl oT))
      · exact .inr (.inr (.inr (.inl ⟨by omega,by omega,by omega⟩)))
      · exact .inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))
    · exact .inr (.inl oT)
  · exact .inl oT
 by_contra! k
 have z:0 ≤ -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32624*(y)-1703462*(τ)+2129330*((BG 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0):= by clear*-k;omega
 refine aUx (xs:=[a,H,ρ,τ,y,t,φ,i,m,(a%2),(a/2),(ρ/2),(τ/2),(τ/4),(τ/8),(t/2),(BG 4 τ),((a+y+ρ-2*τ)/2),((a+y+ρ-2*τ+t)/2),((a+y+ρ-2*τ+t)/4),((t+(a+y+ρ-2*τ+t)/2)/4),(if (1:ℤ) ≤ a then (1:ℤ) else 0)])
  (ds:=[[[R [(0,-7),(4,1)]],[R [(0,9),(4,-1)]],[R [(4,1),(17,-1)]]],[[R [(4,1)]],[R [(5,1)]]],[[R [(1,-7),(3,-20),(4,8),(5,-3)]],[R [(1,-4),(2,-4),(3,-20),(4,8)]]],[[R [(4,1)]],[R [(0,1),(1,-8),(3,-20),(4,8)]],[R [(1,1),(2,-1)]]],[[R [(1,-4),(2,-4),(3,-20),(4,8),(5,4)]],[R [(1,-7),(2,3),(3,-20),(4,24),(5,-3)]],[R [(1,-5),(3,-20),(4,40),(5,-5)]]],[[R [(4,-1),(15,8)],R [(4,1),(15,-8)],R [(4,1),(17,-1)],R [(4,-1),(17,1)]],[R [(0,4),(4,-1)],R [(0,-4),(4,1),(17,-1)],R [(0,4),(4,-1),(17,1)]],[R [(0,-3),(4,1)],R [(17,-1)],R [(17,1)]]],[[R [(0,1),(4,-1)]],[R [(3,-1)]],[R [(1,-1),(3,-3)]],[R [(5,-1)],R [(5,1)],R [(1,-7),(2,3),(3,-20)]],[R [(0,1),(5,-1)],R [(0,-1),(5,1)],R [(1,-4),(3,-11)]]]]) ?_ (S 5 0 (D' 2 [S 1 0 (SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 18 (-1) (S 3 0 (L 0x40104151000c0180004040) (S 4 1 (L 0x101040b10308001000800) (S 14 0 (L 0x41d1001000) (S 3 1 (L 0x2004104e004201005040) (S 12 0 (L 0x4171000800) (S 20 (-2) (S 13 2 (L 0x808300c4024010c0110388018002000) (S 14 1 (L 0x10284172001000) (D' 0 [L 0x4224000400,S 13 4 Wl (S 14 2 (L 0x102841a2001000) (S 18 (-10) (S 4 12 (L 0x14110444bd02440e281008040) (S 13 6 (L 0x41e1000800) (S 14 3 (L 0x102841e2001000) (S 3 6 (L 0x2004104e010201005040) (S 13 8 (L 0x617916505a8499004fc91450881f5b141a48dd400a661501457f0408b7c3314430005f9411381f62850103eb6140) (S 14 4 (L 0x10284212001000) (L 0x67f7c40881f6c941460364006a61714436d9f403775cc4f50444104007f70307f8541112810467f7c140))))))) (L 0x207da3141e36f8450985e459416a1214013f245144a48dd400a6615042df0cc510c008374dc505f679d14c38dbe1060040fb46180))),L 0x2640d100c426e4013f245144a48dd400a6615046bccc4009cd00143300c5f9410412dad85115fa38940]))) (L 0x227b6c515fdbc903207db250656a990436d9f403775cc2113db6507d4111041000d0e249412098c25107f6f21403508f450627b6c140))))))) Wk) (L 0x207db20600e411b5401a985c0610db67c140ddd70413d41101441010042f91f18119a0ae460040fb5f180)) (S 6 0 (L 0x40310244081000800) (D' 4 [S 16 0 Wi (S 11 1 (S 14 0 (L 0x3f9e7c1431f71b2500517d3d18625b5d5502620f50283aa245047b95b140898d8050ec017e9f440441d512180283874508fe79f0180) (S 11 0 (S 12 0 (L 0x200614129c027004c0010148040e000a040) (S 13 2 (L 0x20084861865549f3461238a1f118027ce2f06063ff059402465465090042431822832b2860ca8404473070600bc46c14216fd83500401090c1c311c50f887013e7178180) (S 14 1 Wo (D' 0 [L 0x4214000400,S 13 4 Wb (L 0x7114661861246b42618e9efb1401eda97501f323d02e228cc5084ff358182b5fafc502400145b1606009055714234c9c400e228cc18216bf5f8611d3df6140),L 0x26e0dc5060ea8914369bf84005ffd6540610e14110e28314027a7d050dc0111017050b6806105d37f0406f23c0940])))) (SLin [(1,2),(3,5),(4,-2)] 0 (L 0x100040230004062001000) (S 3 1 (S 12 0 (S 20 (-1) (L 0x20081013500a1011000201048040) (L 0xab2fe81851bdc74a60ccb119898115de6c51156d21d4015a9ff5085597f418235198d060874b08b18019100b8bba81834b28b0504e961161806f71d28612acbfa0180)) (L 0x4181000800)) (S 12 0 Wb (S 4 5 (L 0x85b10851a07db21421ddff05136d9f1003775c4090b6211443d41105050003b2d4850c9a8fd0010b6210609ea08814112dc4946057adb6140) (S 14 1 (L 0x4231001000) (D' 0 [L 0x4234000400,S 13 4 Wk (S 14 2 (L 0x102841b2001000) (S 12 1 (L 0x201940a200880740084068002800) (S 1 2 (L 0x48bbe14367f8c405fa7d100207db251cdb67d00ddd730a45df1021248307cf7f1011011180e100245df050879efe14719fe30505d96d100) (S 18 (-9) (S 4 12 (L 0x501141d1020c00a002000) (S 13 6 (L 0x4211000800) (L 0x6fc3041760d6100207db2509665910367f8c400db67d00ddd7308df86102f504440c404460384037e1810cd71ac40b3fc6100))) (L 0x1a6d9014124fc845056ead7142a2747a51c44906d4045533408d36c81424c915450d400c362840c501ead40d36c805285bab5c18123ce440127e42140))))),L 0x9b83714183aa245105ffd6540610e14110e28314027a7d050dc0111017050b680610769bf8406f23c0940])))))))) (S 18 (-1) (S 6 3 (S 16 1 (S 3 0 (L 0x2001401300d400900040184018002001101004040) (SLin [(1,2),(3,5),(4,-2)] 5 (S 18 (-2) (S 4 4 (L 0x10104101000408200c4012000800) (S 13 2 Wl (S 14 1 (L 0x102841a2001000) (D' 0 [L 0x4254000400,S 13 4 Wj (L 0x4405c140207db250a45df1033bbcc400db67d00ddd731867e010010efc450440446038404877e21492c3c0401dde6100),L 0x2ef21514129252b4611dff2f5401e5465510546c8f180c6471050c8c415507305091081e14827a7d0508ed59c0980])))) (L 0x10504001008405200d0001000800)) (S 18 (-2) (L 0x9c9aa94181f6f4106acf914040fb64509231035446db3e4006eeb903139355505d3f09011750c65048062ea18c5093935514124a1a350040fb7940) (L 0x4b4181428e8c04105e3a59408ef1c4049002314436d9f403775cc39683040fd41110110187a82214225a0c0500763061409cfe840047460140)))) (L 0x4221000800)) (S 18 (-2) (S 4 4 (L 0x141104450d00340310106842281008040) (S 13 2 (L 0x4171000800) (L 0x16566a66188368d14025b5d5502620f50283aa2450a263601411ee56c506c017e9f4408a0e1d1413dcad850441d51218126a0d050106d1a140))) (L 0x24a1e45111d6879405b1a5c51844906d4045533408d324014249f9d0504a5e11015002edd2103140c335054bc2101699200501250f2140))) (L 0x15a045144118cc4502c595a14147d9ec5105246e9405330a414eddc4141206a885058001c57840c57b83d4140d510502b408a140))),S 16 0 Wi (D' 5 [D' 4 [L 0x207dbc504fb8d914411241b501154cd0213d3e850493a6114027a7d050d401950784049e9f414381f6be50b2428100,D' 6 [L 0x1e78e100387efd511b6cf9001bbae4147a8221432001196210082121503ed914211a174007a822140,L 0xf504414710d2f85007a724d40b622585106db3e1406eeb84087a8221427a822050e000229c08511ea088141f31a9850d5f9e1140,L 0x1ea08907608944045b112d4436d9f403775cc23d41140bd4111031000451e31404515940fd4111011a751e50d8c90c0,S 11 1 (L 0xf8bc0424c92a05446db3e4006eeb9027c5e04087b20c14227a83008017208d40c7c5e014140fb6450c67f8d001e26675053d40c0) (L 0x776904004894795842248365022a999057a82205047a822141a00470b0c545144e8f460e07dbd00597ef3504f5044140),L 0x1030400],L 0x1ea088147207db2060066bb594016c44b0610db67c140ddd70408f5044142f5044050c4040e434345007d565d43f504405133fc4d00],L 0x20ffa8c980a494405020a0f51184ded55f500e14e5d445301dc500e417da1834110061fa5618377d9f850f905f6940,D' 4 [L 0x2ba0d3d6122483614022a99850a7a7d01411274c206004f4fa018328106621850113d3e8060103ed7d42513a3d060592140140,D' 6 [L 0x8210c940241bcae610e91e3d40ebb4741080f2a940e417da50c44408615025188a163498129df86503905f6940,L 0x822a4218899d73f501de32f4184e91e3c500ebb47142104548460904548418344100a4b58a18441152106062858d2181798d4c5006ed3a9180,L 0xf5044149ddd2055106db3e1406eeb84087a8221427a822050e0008a3c605005540e5437a822050440fb64181d3a8f400c648100,S 11 1 (L 0x3e2f0052772a265441b6cf8501bbae1021f1780509ec8301429ea03020011602ad50df1780141103ed906073fc4d018c18405044f50100) (L 0x1dda405013ab01f5848920d85008aa661451ea0880605ea0881412810540cc8545513a3d060503ed7d411c77500607d4110140),L 0x102c400],L 0x1ea08814819aed65005b112c18436d9f0503775c1023d411050bd41101431010390d0d1401f559750fd4110141207db206073fc4d00]]),L 0x207db25044bc0e94436d9f403775cc023923a505ea08902f504440c4001921405009ced501f50444007b20d00])),SLin [(1,1),(3,1),(4,-2),(5,1)] (-1) (S 18 (-1) (S 3 0 (S 14 0 (L 0x2001800a00210504040c0008040) (S 10 0 (L 0x81f6c8500f9e5d05db67c400ddd710424683110001fdc04006a617142103ed7c604f472a140) (S 11 1 (L 0x2004103200280145040201044040) (S 18 (-2) (L 0x1d4e51046d42440059d95940a075c418db67d00ddd731491a0c1f2bdc4044016a617408988761421e57b8503a9ca100) (L 0x75394405b5fe903207db2518db67d00ddd7317b2e410184b43044007d304401a985d0234c9005006d7fa14110968403a9ca100))))) (S 4 1 (L 0x101040b102c8001000800) (S 14 0 (L 0x41c1001000) (S 3 1 (S 1 1 (L 0x2004105c804014102000) (S 11 0 (L 0x10084091000800) (S 6 1 (L 0x20014035007101080401410a000) (S 18 (-3) (S 4 4 (L 0x1411050421067002281008040) (S 13 2 Wb (S 14 1 Wc (L 0x70449c50b8dbf794717ff5950184385021e4080508d11f914136e9f8505c0021bc905009bea0545a6f374505b74fc1403c810050c70449c180)))) (S 20 (-1) (L 0x40410884002001000) (S 1 5 (S 2 0 (S 1 4 (L 0x80540384073014404020120011000c00) (S 6 2 (L 0x40310244151000800) (L 0x40710304001004800))) (L 0x2628ec148617a0250207d7714617ff5950184385024c51d8509acc771437003a1c66140307bd40863d80b1872628ec060586e6e140)) (L 0x1fabc908207db25084132ed4436d9f403775cc23f57940bd411103100317f6d001958a408bfaa99471fabc850040e84540))))))) (S 12 0 (L 0x4161000800) (S 20 (-2) (S 13 2 (L 0x808300c4024010c0110348018002000) (S 14 1 Wo (D' 0 [L 0x4214000400,S 13 4 Wb (S 14 2 Wc (S 18 (-10) (S 4 12 (L 0x1411050421023017281008040) (S 13 6 Wj (S 14 3 (L 0x102841d2001000) (S 3 6 (S 12 2 (L 0xaf74b14261791650bc5cc1003cec5450e9237500299854109a802140750c440cc0017e5040040b1e550af74b0505e762a140) (S 16 0 (L 0x8012001403500710408040141044040) (L 0x30bd1050c4dfa9142617916508b9fb104a48dd400a661502185e8850469c3114013800850cc0019dcd8503482a1104dfa9050985e88140))) (S 13 8 (L 0x617916508d511f142207d6c5069237500299854047b7221422df0cc510c0017e50401a84991181f62850103eb6140) (S 14 4 (L 0x10284202001000) (L 0x19fde102207db250a45df10314100db67d00ddd730467e0102f50444104007f70301180e1122810067f78140))))))) (S 6 0 (L 0x81f68c5078dbe114261791650a617a0144a48dd400a6615036319f0500b7c331443000816bb1406a121430e36f84180103ed1860318cf8140) (S 11 0 (L 0x33968b14115da88460985e45947a48dd400a661502448bb050b93088142b6d154500c00114642c600b3d650c576a210600672d161808917605005b68aa180) (D' 3 [L 0x1014400,S 12 1 (L 0xbfe9c40881f6c942657f44036f6a10336d9f403775cc5120084078c0f1011001fdc0c05101a430bfe9c1421c60785046ded4140) (S 2 1 (S 6 1 (S 16 0 (L 0x42b1014800) (L 0x42f1000800)) (S 18 (-9) (S 4 12 (L 0x1411100c10120412141008040281008040) (L 0x17f9841081f6c94736d9f403775cc29643440a3de5101658b0404400b633c401134290d2ff304072c5810312c8685063953100)) (L 0x93f211415bab5c50a89d1e94711241b501154cd0234db205092951c14123ce44054005c54d4500501ead4c16ead706091e7210369b64050127e42140))) (L 0x19fe3102207db251cdb67d00ddd73168b80c1ead644044007f70300f3e810c19fe30508756b21409098306d677100)),L 0x67f8c40881f6c94736d9f403775cc292420ea92d10019f4f85044008894301180e10c19fe305044920c033e9f05024396100]))))),L 0x67f8c40645df10436d9f403775cc119f8040bd4111041001fdc0c04603842867f89940]))) (S 1 0 (L 0x227b6c515fdbc903207db250656a990436d9f403775cc2113db6507d4111041000d0e249451fdbc8500d423d14189edb050082630940) (S 16 0 (L 0x201840310244101001000) (S 14 1 (L 0x3ec241014bf4a850ab9c410340fb6451db6cf9001bbae408b74a71421ea08850c8003e820c50075e1d057a81a4504fb09014197e950500ae710140) (L 0x2fb8d10615ab4321182984d3266087134271841011d9560103f7f54217dc688604456829180366e34860d2c4049ea9686004880bd187bee34406086ad0c841c0)))))))))) Wl) (D' 3 [L 0x207db25065fd710436d9f403775cc4f5044410400286d04011190100207604005afc9940,S 1 0 (L 0x207db2060715d0314436d9f0503775c104f50440510404010be47c600e411b540103ed7c606d7e4c140) (S 6 0 (L 0x403102440a1000800) (S 16 0 (L 0x4201000800) (L 0x5afc9818761791606046698bd184a48dd0500a6614142b5f930505ca001002d7e4c060cc0403d9a6a4602ac351d4030bc87460cb5f930180))),L 0x207db20607deb710436d9f0503775c104f50440510404010be47c600e411b540103ed7c602d7e4c140])]) (S 6 0 (L 0x40710044061000800) (S 16 0 (L 0x41c1000800) (D' 4 [D' 1 [L 0xf61f1001ca5365019f80c0ab6fc410db67d00ddd7313d4111041003d87c1023f8584005896a940,Wf],S 12 (-1) (S 1 2 (L 0x4011411600d28102000) (S 18 1 (L 0xc020c00803e4021000404050006040) (S 16 1 (L 0x802101c400101480210288012001000) (D' 5 [D' 4 [L 0x103ed9018098861400ad3dc61846db3e05006eeb814415be2186023899a143201023899a14233fc4c5213a094d40,D' 6 [L 0x29017503ec001401ca903544db67c400ddd71053d411050d0057c6f30e07db21422c0df40118308140,L 0x4132020400,L 0x2a51d99449c749050d0915814036a7c82611d23c79401d768e509528ecd42208a90860c88471528ecc605142c69182124bff5006b04c7180,L 0x1034401,L 0x6a877d18813d57d50211df4318410b66726010e5e0942d50efa5092a9d2e1834e11cd50efa1819e64c3c609582aa9401ac131c6007f80c6181],L 0x3244a90413a42050903ed914064781400bba08d446db3e4006eeb9001b219450592255021ea08850c8071922545109e3bd00],L 0x30fd2b1423ef388e6012de851403ecf940611a91905401add09510aa6941401b01dec60c7c433c2cb451a74129940,D' 4 [L 0x262185002b4f718611b6cf81401bbae051056f8861808e266850c80408e2668508cff1314540fb6406053a094d40,D' 6 [L 0x114f51543d41294004581295841b6cf8501bbae1057a822050e0051137b750c40fb6418115c09750230610140,L 0x413201c400,L 0x6d01f89842becd7860d0e3d71407f96446613a478f1403aed1c50b680fc542411521060d10473680fc46062858d2181964fed50084cf51180,L 0x1030401,S 3 (-3) (L 0xf71d7540c0e78886104ed9491804fb94451560361c1835c126eb4afe181d53d2850049d93f1802ad83b8604ae87ae180) (L 0x14f3b1949170bcc6610a48dd140a6614408a79d8d42b7c33050f007a79d8c5046179161811e7ff35009de0a9408b607c50582ed900)],L 0x3244a90413a42050d91e05002ee823511b6cf9001bbae4006c865141648954087a822143201c6489514140fb645049e3bd00]])))) (L 0x74283e511b7397142103ed90603504a500ca6d7e505d2fb81421b6cf8501bbae1023a141f509ea088143800ba141f140fea3f403a5f70140),D' 5 [D' 4 [L 0x207db20180540c2150119802d184db67c0500ddd701442b7c4306004713341834010047133418233fc4c51240164d40,S 18 1 (L 0x7daba406011d4141183202553860a89d1e818011d1621601188fe818411241b0601154cc1423ed5d206093245501835010bed5d201807a086c5163a8282180) (L 0x7daba4508443ea51821e75d6e6007d8b4d4018eed64610cdb14540cff99400b08a99984e5b3fc50fc031bf7e0517ed5d2140),S 18 1 (L 0x7daba406011d4141183202553860a89d1e818011d1621601188fe818411241b0601154cc1423ed5d206093245501835010bed5d201857a086c5023a8282180) (L 0x7daba4508443ea51821e75d6e6007d8b4d4018eed64610cdb14540cff99400b08a99984e5b3fc50fc081bf7e0503ed5d2140)],L 0xbdd931421246b426007b253140ef5b3c5107b6a5d407cc8f41052c0214075225c50e403898ac408a498a940,D' 4 [L 0x15030854046600b46136d9f01403775c0510adf10c18011c4cd060d004011c4cd0608cff1314181f6c8060640164d40,S 18 1 (L 0x7daba406011d4141183202553860c4745885804623fa061044906c180455330508fb57481824c9154060d4042fb57480601e821b141a2747a060a3a8282180) (L 0x7daba4508443ea51831f62d350063bb59184336c515033fe65002c22a6661396cff143f00c6fdf81411e75d6e60bed5d2140),S 18 1 (L 0x7daba406011d4141183202553860c4745885804623fa061044906c180455330508fb57481824c9154060d4042fb5748060a89d1e81817a086c5023a8282180) (L 0x7daba4508443ea51831f62d350063bb59184336c515033fe65002c22a6661396cff143f01479d75b9811bf7e0503ed5d2140)]]])))) [R [(0,1),(1,2257060),(2,1742940),(3,5735520),(4,-3997670),(5,-32624),(8,56791),(9,224671),(10,-1003588),(17,2129330)],R [(1,1),(10,-1),(11,-2)],R [(1,-1),(10,1),(11,2)],R [(10,-1)],R [(0,-1),(10,1)],R [(1,-1),(10,1)],R [(1,1),(2,1),(5,1),(6,-2)],R [(1,-1),(2,-1),(5,-1),(6,2)],R [(1,-1)],R [(4,-1)],R [(8,-1)],R [(9,-1)],R [(4,-1),(13,2)],R [(4,1),(13,-2)],R [(3,-1),(12,2)],R [(0,-1),(3,1),(12,-2)],R [(2,-1)],R [(1,-8),(3,-20),(4,8)],R [(17,-1)],R [(0,-4),(4,1),(17,-1)],R [(5,-1)],R [(0,-1),(5,1)],R [(4,-1),(14,4)],R [(4,1),(14,-4)],R [(1,-1),(3,-1),(4,2),(5,-1),(18,2)],R [(1,1),(3,1),(4,-2),(5,1),(18,-2)],R [(6,-1),(16,2)],R [(6,1),(16,-2)],R [(1,-1),(3,-1),(4,2),(5,-1),(6,-1),(20,4)],R [(1,1),(3,1),(4,-2),(5,1),(6,1),(20,-4)],R [(4,-1)]] ?_ (by decide +kernel)
 · intro _ j;simp only[List.mem_cons,List.not_mem_nil,or_false] at j
   rcases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · rcases M with h|h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases N with h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases O with h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases P with h|h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases T with h|h|h
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
   · rcases hq with ⟨e,g⟩|⟨e,g⟩|⟨e,g⟩
     · exact⟨_,.head _,V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),V (by simp only[lA,kY];omega),trivial⟩
   · rcases b with h|h|h|⟨e,g,U⟩|⟨e,g,U⟩
     · exact⟨_,.head _,V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.head _),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.head _)),V (by simp only[lA,kY];linarith only[h]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.tail _ (.head _))),V (by simp only[lA,kY];linarith only[e]),V (by simp only[lA,kY];linarith only[g]),V (by simp only[lA,kY];linarith only[U]),trivial⟩
     · exact⟨_,.tail _ (.tail _ (.tail _ (.tail _ (.head _)))),V (by simp only[lA,kY];linarith only[e]),V (by simp only[lA,kY];linarith only[g]),V (by simp only[lA,kY];linarith only[U]),trivial⟩
 · (refine⟨V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,V ?_,trivial⟩ <;> simp only[lA,kY])
   · linarith only[z]
   · linarith only[f3.1]
   · linarith only[f3.2]
   · linarith only[f4.1]
   · linarith only[f4.2]
   · linarith only[f5]
   · linarith only[f6.1]
   · linarith only[f6.2]
   · linarith only[f7]
   · linarith only[f8]
   · linarith only[f9]
   · linarith only[A]
   · linarith only[o.1]
   · linarith only[o.2]
   · linarith only[q.1]
   · linarith only[q.2]
   · linarith only[B]
   · linarith only[C]
   · linarith only[D]
   · linarith only[J]
   · linarith only[r.1]
   · linarith only[r.2]
   · linarith only[u.1]
   · linarith only[u.2]
   · linarith only[v.1]
   · linarith only[v.2]
   · linarith only[w.1]
   · linarith only[w.2]
   · linarith only[x.1]
   · linarith only[x.2]
   · linarith only[p]
lemma gle {h:ℤ} {l:ℕ} (d:h=4) (c:3≤l/\l≤4):
 uik ⟨286776,1742940,-37148,-32624,-1703462,2129330,0⟩ ulU h l:=by
 subst h
 intro k a H ρ τ y t φ i m s b
 have f:=s.kind
 interval_cases k
 ·have v:=wx s b c
  norm_num[ulU,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=wy s b c
  norm_num[ulU,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=wz s b c
  by_cases e:(1:ℤ) ≤ a <;> norm_num[ulU,tK.Qi,tK.node,KP.eval,e] at v ⊢ <;> linarith only[v]
 ·have v:=wA s b c
  norm_num[ulU,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
 ·have v:=wB s b c
  norm_num[ulU,tK.Qi,tK.node,KP.eval] at v ⊢
  linarith only[v]
lemma bbT {W A R H c S U C B n0 n1 v g E i m h:ℤ} {l:ℕ}
 (b:Pl W A R H c S U C B)
 (a:∀ (p:KP) (r:tK),uik p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A c (262144+U) C B) n0 n1 v g E i m)
 (f:h=4) (u:3≤l/\l≤4) (e:A+4*R≤W-4):
 tK.paid ulU 3997610 W n0 n1 v g E i m:=by
 have d:=a _ _ (gle f u)
 obtain⟨o,s,t,n,k,q,j,w⟩:=b
 unfold tK.paid;simp only[tK.total,KP.eval] at d
 linarith only[o,s,t,n,k,q,j,d,e]
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end UnitBetaLocal0Step63

section UnitBetaOutside63
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] jF
open ProximityPrize.SubmissionBinaryLower.ufn
open ProximityPrize.SubmissionBinaryLower.ufn.Nq
open VE
namespace ajb
variable {x:L} {A T V W J:G} {a H ρ τ y θ γ u i m:ℤ} {k l:ℕ}
set_option maxHeartbeats 1950000
lemma isS (B:bg4 a H ρ τ y θ γ u)
 (z:τ=0→ρ<0->bNJ a H ρ y)
 (M:0<τ->0<a->arb a ρ τ=0->a=H->Ge x (∂ V) 1->False)
 (hD:0≤arb a ρ τ) (ho:τ=0->a%2=1->1≤arb a ρ τ)
 (P:0<τ->arb a ρ τ=0->a%2=1→ρ≤ -2)
 (b:u9T x V a H ρ τ y)
 (D:aI7 A T) (q:l≤4->l=D.j)
 (R:0<τ->al8 x A T V W J a ρ τ y θ)
 (fl:l≤4->bdm l (zz a ρ τ y) (tt θ τ y) (D.kO x)):
 Site 4 l a H ρ τ y (tt θ τ y) (D.kO x) 0 0:=by
 have O:=B.leading_nonnegative
 have ht:=B.numerator_nonnegative
 have hy:=B.source_order
 have hh:=B.middle_nonnegative
 have hw:=B.wronskian_order
 have it:2*tt θ τ y=a+H+y:=by unfold tt;omega
 have n:=B.source_unit_at_denominator_root
 refine⟨by decide,O,ht,it,le_rfl,le_rfl,by omega,by omega,by omega,by omega,fun _=>hh,
  by omega,by omega,by omega,by omega,?_,?_,fl,by omega,?_,?_,by omega,fun _=>⟨⟨θ,γ,u,B⟩,z⟩,by omega,by omega,?_,by omega,?_,?_,?_⟩
 ·intro _
  refine⟨hy,n,hD,ho,fqW B,?_,?_,?_,?_⟩
  ·intro h e
   exact⟨(lMS B e h).1,fun S=>⟨P h e S,(lMR B e h S).1⟩⟩
  ·intro d F
   have v:=n oT
   have i:=B.middle_wronskian_contact
   have g:=B.leading_parity
   have k:=fqW B
   unfold arb at k
   have e:=B.minimum_alternative
   clear*-e d F v hw i g k O hh
   rcases e with h|h|h<;> first | lia | omega
  ·intro d w N t
   have v:=n oT
   have c:=R oT 0 oT le_rfl oT oT
    (by unfold zz;omega) oT oT
   have p:=c.agX.1 (by unfold zz;omega)
   unfold zz at p
   omega
  ·intro d w N t
   have v:=n oT
   have c:=R oT 6 oT oQ oT oT
    (by unfold zz;omega) oT oT
   rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=5 by omega] at c
   obtain⟨p,_⟩:=eh9 (c.tf.prod (c.zat oQ)) c.base oQ
   omega
 ·intro _
  have g:=B.minimum_alternative
  have i:=B.middle_wronskian_contact
  have hp:=B.plane_pole
  have F:=B.determinant_order
  have k:=fqW B
  unfold arb at k
  refine⟨?_,?_,?_,?_,?_,?_⟩
  ·intro U r P
   have h0:=n oT
   clear*-U r P h0 hw O i g hp F k
   rcases g with h|h|h <;> first | lia | omega
  ·intro U r w P
   have h0:=n oT
   clear*-U r w P h0 hw O i g hp F k
   rcases g with h|h|h <;> first | lia | omega
  ·intro r U
   by_contra wc
   have pk:=z U oT
   unfold bNJ at pk
   omega
  ·intro r t ll lu f pa
   exact lNj B D R M (by rw[←q lu];omega) f pa r t
  ·intro r t ll lu f pa
   exact jWr B D R (by rw[←q lu];omega) f pa r t
  ·intro wf r f wg wb
   have e:=q oT
   have v:=n oT
   have C:=R oT 1 oT oQ oT oT
    (by unfold zz;omega) oT oT
   rw[D.f0 oT]
   exact C.a8j (D.a oT) wb (Or.inl le_rfl)

 ·intro _ d w N t u
  have v:=n oT
  have c:=R oT 6 oT oQ oT oT
   (by unfold zz;omega) oT oT
  rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=4 by omega] at c
  -- If both derivatives vanish,differentiating the order-six b
  -- forces the derivative of V to vanish at this place.
  have wd:D.j≤2:=(q oT).symm.le.trans u
  have we:=q oT
  interval_cases hj:D.j
  ·refine⟨?_,by omega⟩
   rw[D.f0 hj]
   exact le_trans oQ (c.bED (D.a hj))
  ·refine⟨?_,by omega⟩
   rw[D.f1 hj]
   exact le_trans oQ (c.cKu (D.s hj) oQ)
  ·have m:=c.cY6 (D.sz hj.ge) oQ
   exact False.elim (M oT oT (by unfold arb;omega) oT m)
 ·intro _ d w N u
  have v:=n oT
  have c:=R oT 1 oT oQ oT oT
   (by unfold zz;omega) oT oT
  have e:D.j=0:=by have:=q oT;omega
  rw[D.f0 e]
  apply le_trans _ (c.bED (D.a e))
  unfold zz
  omega
 ·intro _ wa d w N t
  have v:=n oT
  have c:=R oT 12 oT oQ oT oT
   (by unfold zz;omega) oT oT
  rw[show zz a ρ τ y= -8 by unfold zz;omega,show tt θ τ y=8 by omega] at c
  have e:D.j=1:=by have:=q oT;omega
  rw[D.f1 e]
  exact le_trans oQ (c.cKu (D.s e) oQ)
 ·intro _ wa d w N t
  have v:=n oT
  have c:=R oT 1 oT oQ oT oT
    (by unfold zz;omega) oT oT
  rw[show zz a ρ τ y= -3 by unfold zz;omega,show tt θ τ y=3 by omega] at c
  have dj:D.j=0:=by have:=q oT;omega
  rw[D.f0 dj]
  exact le_trans oQ (c.bED (D.a dj))
 ·intro le f
  rw[q le]
  unfold arb at hD
  exact(R oT).aoP D b O hy.1 f oT oT hy.2
 ·intro _ d w N t lo hi
  have v:=n oT
  have c:=R oT 6 oT oQ oT oT
   (by unfold zz;omega) oT oT
  rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=4 by omega] at c
  have o:2≤D.j:=(q hi) ▸ lo
  exact M oT oT (by unfold arb;omega) oT
   (c.cY6 (D.sz o) oQ)
end ajb
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitBetaOutside63

section UnitBetaMake60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] jF
open ProximityPrize.SubmissionBinaryLower.ufn
open ProximityPrize.SubmissionBinaryLower.ufn.Nq
open VE
namespace ajb
variable {x:L} {A T V W J:G} {a H ρ τ y θ γ u i m:ℤ} {k l:ℕ}
set_option maxHeartbeats 3000000
lemma atD.map {p q:Prop} (h:atD l a u θ ρ p) (f:p->q):
 atD l a u θ ρ q:=
 ⟨h.A,h.par,fun b c d e=>f (h.stand b c d e),h.fast,h.slow,
  fun b c d e=>f (h.tip b c d e),h.second,h.odd,fun b c d e=>f (h.plus b c d e),h.third,h.more,fun b c d e=>f (h.higher b c d e)⟩
private lemma ws (B:aOI 2 a H ρ τ y θ γ u)
  (l:τ=4) (j:8*a+20*ρ-8*τ=4) (g:a%2=1):1≤ H:=by
 have k:=B.leading_nonnegative
 have m:=B.wronskian_order
 have c:=B.middle_wronskian_contact
 have n:y=1:=B.source_order.trans (ite_eq_left oT)
 have b:=B.caK
 norm_num[ufX,uhx] at c b
 have d:=B.middle_high oQ
 have f:ρ≤-1:=by
  by_contra! h
  have e:0≤ρ:=by omega
  have d:ρ≤1:=by omega
  interval_cases ρ<;>omega
 rcases b with h|h|h<;> first | lia | omega
private lemma wq (B:aOI 2 a H ρ τ y θ γ u)
 (f:τ=2∨τ=4) (e:ρ=0) (d:8*a+20*ρ-8*τ=8):H≠0:=by
 have g:=B.wronskian_order
 have c:=B.middle_wronskian_contact
 have j:y=1:=B.source_order.trans (ite_eq_left oT)
 have b:=B.caK
 norm_num[ufX,uhx] at c b
 rcases b with h|h|h<;> first | lia | omega
lemma iNt (B:aOI k a H ρ τ y θ γ u) (hk:k≤3)
 (U:0≤bmj k a ρ τ) (h0:k=0->1≤bmj k a ρ τ)
 (h3:k=3->6≤bmj k a ρ τ) (s3:k=3->a=1) (wa:k=3->2≤ H)
 (O:k=1->arb a ρ τ= -8->a+1≤H)
 (o:u9T x V a H ρ τ y)
 (D:aI7 A T) (S:l≤4->l=D.j)
 (R:0<τ->al8 x A T V W J a ρ τ y θ)
 (fl:l≤4->bdm l (zz a ρ τ y) (tt θ τ y) (D.kO x))
 (wd:0≤ i) (we:0≤ m)
 (g1:k=1->2≤a->1≤H->4≤τ->1≤ i)
 (g2:k=2->1≤a->1≤H->8≤τ->1≤ i)
 (g4:k=1->2≤a->1≤H->4≤τ->Ge x (∂ V) 1->1≤ m)
 (P:k=2->2≤a->1≤H->Ge x (∂ V) 1->False):
 Site k l a H ρ τ y (tt θ τ y) (D.kO x) i m:=by
 have ht:=B.numerator_order
 have F:=B.leading_nonnegative
 have hw:=B.wronskian_order
 have r (p:0<τ):y=1:=B.source_order.trans (ite_eq_left p)
 have it:2*tt θ τ y=a+H+y:=by unfold tt;omega
 have s:=l6H B
 refine⟨by omega,F,ht,it,wd,we,g1,g2,fun _=>B.source_order,fun _=>B.middle_lower,
  B.middle_high,?_,?_,?_,?_,by omega,by omega,fl,?_,by omega,by omega,?_,by omega,?_,?_,by omega,fun _=>⟨θ,γ,u,B⟩,by omega,?_,by omega⟩
 ·intro h
  subst k
  have n:=h0 rfl
  norm_num[bmj,u6J,arb,uqe,uhx] at s n
  exact⟨by omega,by omega⟩
 ·intro h
  subst k
  norm_num[bmj,u6J,arb,uqe,uhx] at s U
  refine⟨by omega,by omega,fun e=>⟨(lZy B e).1,O rfl e⟩,lPd B,?_⟩
  intro wc wb he wh
  have t:=r oT
  have c:=R oT 0
  have q:=c (by unfold tt;omega) le_rfl oT oT
   (by unfold zz;omega) oT oT
  have f:=q.agX.1 (by unfold zz;omega)
  unfold zz at f
  omega
 ·intro h
  subst k
  norm_num[bmj,u6J,arb,uqe,uhx] at s U
  refine⟨by omega,by omega,fun e=>⟨fun wg=>(fts B e wg).1,fun z=>mgn B e oT⟩,
   ws B,wq B,?_⟩
  intro he wc wb
  have t:=r oT
  have lo:=(fts B he oT).1
  have q:=R oT 0 (by unfold tt;omega) le_rfl oT oT
   (by unfold zz;omega) oT oT
  have f:=q.agX.1 (by unfold zz;omega)
  unfold zz at f
  omega
 ·intro h
  have n:=h3 h
  rw[h] at n
  norm_num[bmj,u6J,arb] at n
  have p:=wa h
  exact⟨by omega,s3 h,by omega⟩
 ·intro eq N ea er eh da v
  have t:=r oT
  have u:=R oT 3 (by unfold tt;omega) oQ oT oT
   (by unfold zz;omega) oT oT
  rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=4 by omega] at u
  exact g4 eq oT oT oT (u.jRA D ((S v) ▸ da))
 ·intro v C g
  have wj:a+1≤H:=by
   rcases g with ⟨e,b⟩|⟨e,b⟩
   ·exact O e b
   rw[e] at B
   exact(fts B b oT).1
  have t:=r oT
  have p:0< tt θ τ y:=by omega
  have w:=(R oT).afX D t oT F p (g.imp And.right And.right)
  rw[S v]
  apply w.map
  intro hz
  by_cases sm:a≤1
  ·exact Or.inl sm
  rcases g with ⟨e,_⟩|⟨e,_⟩
  ·exact Or.inr ⟨e,g4 e oT oT oT hz⟩
  exact False.elim (P e oT oT hz)

 ·intro _ N ea er eh v
  have t:=r oT
  have u:=R oT 0 (by unfold tt;omega) le_rfl oT oT
   (by unfold zz;omega) oT oT
  rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=2 by omega] at u
  have wi:=S oT
  have zero:D.j=0:=by
   by_contra nz
   have d:=u.par (D.az oT) oQ
   exact(by decide: ¬ ((2:ℤ)+(-4))%4=0) d
  rw[D.f0 zero]
  have wf:=u.bED (D.a zero)
  exact⟨by omega,le_trans oQ wf⟩
 ·intro _ N ea er eh
  have t:=r oT
  have u:=R oT 0 (by unfold tt;omega) le_rfl oT oT
   (by unfold zz;omega) oT oT
  have d:=u.agX.1 (by unfold zz;omega)
  unfold zz at d
  omega

 ·intro v C
  rw[S v]
  have hb:=B.middle_lower
  have t:=r oT
  have M:-12≤8*a+20*ρ-8*τ:=by
   interval_cases k <;>
    norm_num[bmj,u6J,arb] at U h0 h3 <;>omega
  exact(R oT).aoP D o F oT C oT M oT
end ajb
end ProximityPrize.SubmissionBinaryLower.ubQ
end UnitBetaMake60

section UnitBetaTwo60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] jF
open ubi NQ Ew VE
open ProximityPrize.SubmissionBinaryLower.BetaKernel.aBJ
open ProximityPrize.SubmissionBinaryLower.ufn
namespace ajb
set_option linter.unusedSectionVars false
local notation "I" => BinaryIRSProfile.Index
variable {D:kA} {S:pX D} {p q r:K[X]}
variable {d:alJ S p q r} {g:K}
private lemma wm (f:K[X][X]) (x y:K)
 (a:∀ j:ℕ,j<3->((tU x y f).coeff j).coeff 0=0)
 (bound:(f.map (evalRingHom x)).natDegree≤2):
 f.map (evalRingHom x)=0:=by
 apply(taylorEquiv y).injective
 rw[map_zero]
 change taylor y (f.map (evalRingHom x))=0
 apply Polynomial.ext_iff.mpr
 intro j
 rw[coeff_zero]
 by_cases b:j<3
 ·rw[←urd,residue,coeff_map]
  exact(coeff_zero_eq_eval_zero _).symm.trans (a j b)
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_taylor]
 omega
private lemma wn (f:K[X]) (x:K) (h:2≤f.rootMultiplicity x):
 f.derivative.eval x=0:=by
 by_cases n:f.derivative=0
 ·rw[n,eval_zero]
 exact(rootMultiplicity_pos n).mp (by
  have t:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero f x n
  omega)
lemma jRj (i:I) (e:D.k i=2)
 (a:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
 (m:2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
 (o:2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i))
 (u:(D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0):False:=by
 let x:=BinaryIRSProfile.domain i
 have d:=D.unm i
 have l:(D.gj 2).eval x=0:=by
  exact(rootMultiplicity_pos D.GV).mp (by unfold x;omega)
 have f:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (ulj D 1).symm
 have g:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ulj D 2).symm
 rcases a with c|c
 ·apply c
  apply wm _ x (D.y i) (fun j b=>d.1 0 j (by rw[e];omega))
  have p:(D.f0.map (evalRingHom x)).natDegree≤5:=natDegree_map_le.trans D.uj0
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n h
  by_cases b:5<n
  ·exact coeff_eq_zero_of_natDegree_lt oT
  interval_cases n
  ·rw[coeff_map,f];exact wn _ _ o
  ·exact u
  ·rw[coeff_map,g];exact wn _ _ m
 ·apply c
  apply wm _ x (D.y i) (fun j b=>d.2 0 j (by rw[e];omega))
  have p:(D.f1.map (evalRingHom x)).natDegree≤4:=natDegree_map_le.trans D.uhq.le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n h
  by_cases b:4<n
  ·exact coeff_eq_zero_of_natDegree_lt oT
  interval_cases n
  ·rw[coeff_map,D.co6 3 oQ,map_zero]
  ·rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2];exact l
