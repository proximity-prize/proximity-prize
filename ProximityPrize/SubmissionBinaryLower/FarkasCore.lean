import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.FQ
inductive E where
 | v:Nat->E
 | k:Int->E
 | add:E->E->E
 | sub:E->E->E
 | mul:Int->E->E
 | mulr:E->Int->E
 | neg:E->E
inductive R where
 | le:E->E->R
 | lt:E->E->R
 | ge:E->E->R
 | gt:E->E->R
 | eq:E->E->R
noncomputable def get (l:List Int):Nat->Int:=
 @List.rec Int (fun _=>Nat->Int) (fun _=>0)
  (fun x _ a i=> @Nat.casesOn (fun _=>Int) i x (fun j=>a j)) l
noncomputable def den (env:List Int) (e:E):Int:=
 @E.rec (fun _=>Int) (fun i=>get env i) (fun c=>c) (fun _ _ x y=>x + y)
  (fun _ _ x y=>x-y) (fun c _ x=>c * x) (fun _ c x=>x * c) (fun _ x=>-x) e
noncomputable def bx2 (env:List Int) (r:R):Prop:=
 @R.casesOn (fun _=>Prop) r (fun a b=>den env a<=den env b) (fun a b=>den env a < den env b)
  (fun a b=>den env a>=den env b) (fun a b=>den env a > den env b)
  (fun a b=>den env a=den env b)
@[reducible] noncomputable def All (env:List Int) (rs:List R):Prop:=
 @List.rec R (fun _=>Prop) True (fun r _ c=>bx2 env r/\c) rs
noncomputable def nrm (e:E):Nat:=
 @E.rec (fun _=>Nat) (fun _=>1) (fun c=>c.natAbs) (fun _ _ x y=>Nat.add x y)
  (fun _ _ x y=>Nat.add x y) (fun c _ x=>Nat.mul c.natAbs x) (fun _ c x=>Nat.mul c.natAbs x)
  (fun _ x=>x) e
noncomputable def ev (env:List Int) (e:E):Int:=
 @E.rec (fun _=>Int) (fun i=>get env i) (fun c=>c) (fun _ _ x y=>Int.add x y)
  (fun _ _ x y=>Int.sub x y) (fun c _ x=>Int.mul c x) (fun _ c x=>Int.mul x c)
  (fun _ x=>Int.neg x) e
noncomputable def val (env:List Int) (r:R):Int:=
 @R.casesOn (fun _=>Int) r (fun a b=>Int.sub (ev env b) (ev env a))
  (fun a b=>Int.sub (Int.sub (ev env b) (ev env a)) 1)
  (fun a b=>Int.sub (ev env a) (ev env b))
  (fun a b=>Int.sub (Int.sub (ev env a) (ev env b)) 1)
  (fun a b=>Int.sub (ev env b) (ev env a))
noncomputable def rn (r:R):Nat:=
 @R.casesOn (fun _=>Nat) r (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1)
  (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1) (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1)
  (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1) (fun a b=>Nat.add (Nat.add (nrm a) (nrm b)) 1)
noncomputable def isEq (r:R):Bool:=
 @R.casesOn (fun _=>Bool) r (fun _ _=>false) (fun _ _=>false) (fun _ _=>false)
  (fun _ _=>false) (fun _ _=>true)
noncomputable def run (env:List Int) (e:List R):List Int->Int×Nat×Bool:=
  @List.rec R (fun _=>List Int->Int×Nat×Bool) (fun _=>(0,0,true))
    (fun r _ b f=> @List.casesOn Int (fun _=>Int×Nat×Bool) f (0,0,true)
      (fun w a=> @Prod.casesOn Int (Nat×Bool) (fun _=>Int×Nat×Bool) (b a)
        (fun v c=> @Prod.casesOn Nat Bool (fun _=>Int×Nat×Bool) c
          (fun m d=>(Int.add v (Int.mul w (val env r)),Nat.add m (Nat.mul w.natAbs (rn r)),
            (isEq r || decide (0<=w)) && d))))) e
noncomputable def chc (B:Int):Int->List Int->Bool:=
 fun p l=> @List.rec Int (fun _=>Int->Bool) (fun _=>true)
  (fun x _ a p=>decide (x=p) && a (Int.mul p B)) l p
noncomputable def fin (B:Int) (t:Int×Nat×Bool):Bool:=
  @Prod.casesOn Int (Nat×Bool) (fun _=>Bool) t (fun v a=>
    @Prod.casesOn Nat Bool (fun _=>Bool) a (fun m b=>
      b && decide (v < 0) && decide (Int.neg v<=(m:Int)) && decide (2 * (m:Int) < B)))
noncomputable def dtv (a:List Int) (B:Int) (b:List R) (c:List Int):Bool:=
 chc B B a && fin B (run a b c)
section Sound
lemma get_nil (i:Nat):get [] i=0:=rfl
lemma lS4 (x:Int) (l:List Int):get (x::l) 0=x:=rfl
lemma lS3 (x:Int) (l:List Int) (i:Nat):get (x::l) (i + 1)=get l i:=rfl
variable (env:List Int)
lemma jlV (i:Nat):den env (.v i)=get env i:=rfl
lemma jlU (c:Int):den env (.k c)=c:=rfl
lemma den_add (a b:E):den env (.add a b)=den env a + den env b:=rfl
lemma iVS (a b:E):den env (.sub a b)=den env a-den env b:=rfl
lemma den_mul (c:Int) (a:E):den env (.mul c a)=c * den env a:=rfl
lemma iMp (a:E) (c:Int):den env (.mulr a c)=den env a * c:=rfl
lemma iVR (a:E):den env (.neg a)=-den env a:=rfl
lemma bjR (a b:Int):Int.sub a b=a-b:=rfl
lemma aJO: ∀ e:E,ev env e=den env e
 | .v i=>rfl
 | .k c=>rfl
 | .add a b=>by
  show Int.add (ev env a) (ev env b)=den env a + den env b
  rw[aJO a,aJO b];rfl
 | .sub a b=>by
  show Int.sub (ev env a) (ev env b)=den env a-den env b
  rw[aJO a,aJO b];rfl
 | .mul c a=>by
  show Int.mul c (ev env a)=c * den env a
  rw[aJO a];rfl
 | .mulr a c=>by
  show Int.mul (ev env a) c=den env a * c
  rw[aJO a];rfl
 | .neg a=>by
  show Int.neg (ev env a)=-den env a
  rw[aJO a];rfl
lemma jRE (i:Nat):nrm (.v i)=1:=rfl
lemma jRD (c:Int):nrm (.k c)=c.natAbs:=rfl
lemma iXn (a b:E):nrm (.add a b)=nrm a + nrm b:=rfl
lemma iXq (a b:E):nrm (.sub a b)=nrm a + nrm b:=rfl
lemma iXo (c:Int) (a:E):nrm (.mul c a)=c.natAbs * nrm a:=rfl
lemma iNE (a:E) (c:Int):nrm (.mulr a c)=c.natAbs * nrm a:=rfl
lemma iXp (a:E):nrm (.neg a)=nrm a:=rfl
def dot:List Int->List Int->Int
 | x::xs,e::es=>x * e + dot xs es
 | _,_=>0
def amN:List Int->List Int->List Int
 | [],ys=>ys
 | x::xs,[]=>x::xs
 | x::xs,y::ys=>(x + y)::amN xs ys
def apJ (c:Int):List Int->List Int
 | []=>[]
 | x::xs=>c * x::apJ c xs
def ayr:Nat->List Int
 | 0=>[1]
 | n + 1=>0::ayr n
lemma bsG: ∀ (xs ys env:List Int),dot (amN xs ys) env=dot xs env + dot ys env
 | [],ys,env=>by simp[amN,dot]
 | x::xs,[],env=>by cases env<;>simp[amN,dot]
 | x::xs,y::ys,[]=>by simp[amN,dot]
 | x::xs,y::ys,e::es=>by
  simp only[amN,dot,bsG xs ys es];ring
lemma bsh (c:Int): ∀ (xs env:List Int),dot (apJ c xs) env=c * dot xs env
 | [],env=>by simp[apJ,dot]
 | x::xs,[]=>by simp[apJ,dot]
 | x::xs,e::es=>by simp only[apJ,dot,bsh c xs es];ring
lemma hLd: ∀ (i:Nat) (env:List Int),dot (ayr i) env=get env i
 | 0,[]=>rfl
 | 0,e::es=>by simp[ayr,dot,lS4]
 | n + 1,[]=>by simp[ayr,dot,get_nil]
 | n + 1,e::es=>by simp[ayr,dot,lS3,hLd n es]
def lin:E->List Int
 | .v i=>ayr (i + 1)
 | .k c=>[c]
 | .add a b=>amN (lin a) (lin b)
 | .sub a b=>amN (lin a) (apJ (-1) (lin b))
 | .mul c a=>apJ c (lin a)
 | .mulr a c=>apJ c (lin a)
 | .neg a=>apJ (-1) (lin a)
lemma a5i: ∀ a:E,den env a=dot (lin a) (1::env)
 | .v i=>by
  rw[jlV,lin,hLd];rfl
 | .k c=>by simp[jlU,lin,dot]
 | .add a b=>by rw[den_add,lin,bsG,a5i a,a5i b]
 | .sub a b=>by
  rw[iVS,lin,bsG,bsh,a5i a,a5i b];ring
 | .mul c a=>by rw[den_mul,lin,bsh,a5i a]
 | .mulr a c=>by rw[iMp,lin,bsh,a5i a];ring
 | .neg a=>by rw[iVR,lin,bsh,a5i a];ring
def bnd (M:Nat) (xs:List Int):Prop:= ∀ x∈xs,x.natAbs<=M
lemma f0n (M:Nat):bnd M []:=by simp[bnd]
lemma b0h {M:Nat} {x:Int} {xs:List Int}:bnd M (x::xs)↔x.natAbs<=M/\bnd M xs:=by
 simp[bnd]
lemma ccu {M N:Nat} {xs:List Int} (h:M<=N) (b:bnd M xs):bnd N xs:=
 fun x a=>le_trans (b x a) h
lemma bzf {M N:Nat}: ∀ {xs ys:List Int},bnd M xs->bnd N ys->bnd (M + N) (amN xs ys)
 | [],ys,_,hy=>ccu (by omega) hy
 | x::xs,[],hx,_=>ccu (by omega) hx
 | x::xs,y::ys,hx,hy=>by
  rw[b0h] at hx hy
  rw[amN,b0h]
  exact⟨le_trans (Int.natAbs_add_le x y) (Nat.add_le_add hx.1 hy.1),bzf hx.2 hy.2⟩
lemma byI {M:Nat} (c:Int): ∀ {xs:List Int},bnd M xs->bnd (c.natAbs * M) (apJ c xs)
 | [],_=>f0n _
 | x::xs,hx=>by
  rw[b0h] at hx
  rw[apJ,b0h,Int.natAbs_mul]
  exact⟨Nat.mul_le_mul_left _ hx.1,byI c hx.2⟩
lemma fQc: ∀ i:Nat,bnd 1 (ayr i)
 | 0=>by simp[bnd,ayr]
 | n + 1=>by rw[ayr,b0h];exact⟨by simp,fQc n⟩
lemma a5G: ∀ a:E,bnd (nrm a) (lin a)
 | .v i=>by rw[jRE,lin];exact fQc _
 | .k c=>by rw[jRD,lin,b0h];exact⟨le_refl _,f0n _⟩
 | .add a b=>by rw[iXn,lin];exact bzf (a5G a) (a5G b)
 | .sub a b=>by
  rw[iXq,lin]
  have:=bzf (a5G a) (byI (-1) (a5G b))
  simpa using this
 | .mul c a=>by rw[iXo,lin];exact byI c (a5G a)
 | .mulr a c=>by rw[iNE,lin];exact byI c (a5G a)
 | .neg a=>by
  rw[iXp,lin]
  have:=byI (-1) (a5G a)
  simpa using this
def nfL:R->List Int
 | .le a b=>amN (lin b) (apJ (-1) (lin a))
 | .lt a b=>amN (amN (lin b) (apJ (-1) (lin a))) [-1]
 | .ge a b=>amN (lin a) (apJ (-1) (lin b))
 | .gt a b=>amN (amN (lin a) (apJ (-1) (lin b))) [-1]
 | .eq a b=>amN (lin b) (apJ (-1) (lin a))
lemma f9e:dot [-1] (1::env)=-1:=by simp[dot]
lemma val_eq (r:R):val env r=dot (nfL r) (1::env):=by
 cases r with
 | le a b=>
  show Int.sub (ev env b) (ev env a)=_
  rw[bjR,nfL,bsG,bsh,aJO,aJO,a5i,a5i];ring
 | lt a b=>
  show Int.sub (Int.sub (ev env b) (ev env a)) 1=_
  rw[bjR,bjR,nfL,bsG,bsG,bsh,f9e,aJO,aJO,a5i,
   a5i];ring
 | ge a b=>
  show Int.sub (ev env a) (ev env b)=_
  rw[bjR,nfL,bsG,bsh,aJO,aJO,a5i,a5i];ring
 | gt a b=>
  show Int.sub (Int.sub (ev env a) (ev env b)) 1=_
  rw[bjR,bjR,nfL,bsG,bsG,bsh,f9e,aJO,aJO,a5i,
   a5i];ring
 | eq a b=>
  show Int.sub (ev env b) (ev env a)=_
  rw[bjR,nfL,bsG,bsh,aJO,aJO,a5i,a5i];ring
lemma iUZ (r:R):bnd (rn r) (nfL r):=by
 have c:bnd 1 [-1]:=by simp[bnd]
 cases r with
 | le a b=>
  have:=bzf (a5G b) (byI (-1) (a5G a))
  exact ccu (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp)<;>omega) this
 | lt a b=>
  have:=bzf (bzf (a5G b) (byI (-1) (a5G a))) c
  exact ccu (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp)<;>omega) this
 | ge a b=>
  have:=bzf (a5G a) (byI (-1) (a5G b))
  exact ccu (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp)<;>omega) this
 | gt a b=>
  have:=bzf (bzf (a5G a) (byI (-1) (a5G b))) c
  exact ccu (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp)<;>omega) this
 | eq a b=>
  have:=bzf (a5G b) (byI (-1) (a5G a))
  exact ccu (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp)<;>omega) this
lemma iCH (r:R) (h:bx2 env r):0<=val env r/\(isEq r=true->val env r=0):=by
 cases r with
 | le a b=>
  have d:den env a<=den env b:=h
  refine⟨?_,fun c=>absurd (show false=true from c) Bool.false_ne_true⟩
  show 0<=Int.sub (ev env b) (ev env a)
  rw[bjR,aJO,aJO];omega
 | lt a b=>
  have d:den env a < den env b:=h
  refine⟨?_,fun c=>absurd (show false=true from c) Bool.false_ne_true⟩
  show 0<=Int.sub (Int.sub (ev env b) (ev env a)) 1
  rw[bjR,bjR,aJO,aJO];omega
 | ge a b=>
  have d:den env a>=den env b:=h
  refine⟨?_,fun c=>absurd (show false=true from c) Bool.false_ne_true⟩
  show 0<=Int.sub (ev env a) (ev env b)
  rw[bjR,aJO,aJO];omega
 | gt a b=>
  have d:den env a > den env b:=h
  refine⟨?_,fun c=>absurd (show false=true from c) Bool.false_ne_true⟩
  show 0<=Int.sub (Int.sub (ev env a) (ev env b)) 1
  rw[bjR,bjR,aJO,aJO];omega
 | eq a b=>
  have d:den env a=den env b:=h
  have e:val env (.eq a b)=0:=by
   show Int.sub (ev env b) (ev env a)=0
   rw[bjR,aJO,aJO];omega
  exact⟨by rw[e],fun _=>e⟩
def biU:List R->List Int->List Int
 | r::rs,w::ws=>amN (biU rs ws) (apJ w (nfL r))
 | _,_=>[]
lemma iYF (a:List Int):run env [] a=(0,0,true):=rfl
lemma mlq (r:R) (a:List R):run env (r::a) []=(0,0,true):=rfl
lemma flp (r:R) (a:List R) (w:Int) (b:List Int):
    run env (r::a) (w::b)=
      (Int.add (run env a b).1 (Int.mul w (val env r)),
        Nat.add (run env a b).2.1 (Nat.mul w.natAbs (rn r)),
        (isEq r || decide (0<=w)) && (run env a b).2.2):=rfl
lemma f3l: ∀ (rs:List R) (ws:List Int),(run env rs ws).1=dot (biU rs ws) (1::env)
 | [],ws=>by rw[iYF];cases ws<;>simp[biU,dot]
 | r::rs,[]=>by rw[mlq];simp[biU,dot]
 | r::rs,w::ws=>by
  rw[flp,biU,bsG,bsh, <- f3l rs ws, <- val_eq];rfl
lemma f3k: ∀ (rs:List R) (ws:List Int),bnd (run env rs ws).2.1 (biU rs ws)
 | [],ws=>by cases ws<;>simp[biU,bnd]
 | r::rs,[]=>by simp[biU,bnd]
 | r::rs,w::ws=>by
  rw[flp,biU]
  exact bzf (f3k rs ws) (byI w (iUZ r))
lemma iJb (r:R) (a:List R):All env (r::a)=(bx2 env r/\All env a):=rfl
lemma fOZ (a:List Int): ∀ (rs:List R) (ws:List Int),All env rs ->
  (run a rs ws).2.2=true->0<=dot (biU rs ws) (1::env)
 | [],ws,_,_=>by cases ws<;>simp[biU,dot]
 | r::rs,[],_,_=>by simp[biU,dot]
 | r::rs,w::ws,h,hok=>by
  rw[iJb] at h
  rw[flp] at hok
  simp only[Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hok
  have e:=fOZ a rs ws h.2 hok.2
  have b:=iCH env r h.1
  rw[biU,bsG,bsh, <- val_eq]
  rcases hok.1 with c | d
  ·rw[b.2 c];omega
  ·have:=Int.mul_nonneg d b.1;omega
def aBn (B:Int):Nat->Int->List Int
 | 0,_=>[]
 | n + 1,p=>p::aBn B n (p * B)
lemma izF (B p x:Int) (l:List Int):
 chc B p (x::l)=(decide (x=p) && chc B (Int.mul p B) l):=rfl
lemma fTh (B:Int): ∀ (l:List Int) (p:Int),chc B p l=true->l=aBn B l.length p
 | [],p,_=>rfl
 | x::l,p,h=>by
  rw[izF] at h
  simp only[Bool.and_eq_true,decide_eq_true_eq] at h
  have a:=fTh B l _ h.2
  rw[List.length_cons,aBn,h.1]
  exact congrArg (List.cons p) a
lemma fqG (B:Int): ∀ (n:Nat) (g:List Int) (p q:Int),
  dot g (aBn B n (p * q))=p * dot g (aBn B n q)
 | 0,g,p,q=>by cases g<;>simp[aBn,dot]
 | n + 1,[],p,q=>by simp[aBn,dot]
 | n + 1,x::g,p,q=>by
  rw[aBn,aBn,dot,dot,mul_assoc,fqG B n g p (q * B)];ring
lemma hUM (B h a:Int) (M:Nat) (c:2 * (M:Int) < B) (d:a.natAbs<=M)
    (g:(a + B * h).natAbs<=M):h=0:=by
  rcases lt_trichotomy h 0 with f | b | e
  · have:B * h <=-B:=by nlinarith
    omega
  ·exact b
  · have:B<=B * h:=by nlinarith
    omega
lemma hJg (B:Int) (M:Nat) (b:2 * (M:Int) < B):
  ∀ (n:Nat) (g:List Int),bnd M g->dot g (aBn B n 1)=0 ->
   ∀ e:List Int,e.length=n->dot g e=0
 | 0,g,_,_,e,he=>by
  rw[List.length_eq_zero_iff] at he;subst he;cases g<;>rfl
 | n + 1,[],_,_,e,_=>by cases e<;>rfl
 | n + 1,a::g,hb,h0,e,he=>by
  rw[b0h] at hb
  rw[aBn,dot,mul_one,show (1:Int) * B=B * 1 by ring,fqG] at h0
  have c:=hUM B (dot g (aBn B n 1)) a M b hb.1 (by rw[h0];simp)
  rw[c] at h0
  have d:a=0:=by simpa using h0
  cases e with
  | nil=>simp at he
  | cons x e=>
   simp only[List.length_cons,Nat.add_right_cancel_iff] at he
   rw[dot,d,hJg B M b n g hb.2 c e he];simp
lemma i8i (B V:Int) (m:Nat) (a:Bool):
  fin B (V,m,a)=(a && decide (V < 0) && decide (Int.neg V<=(m:Int)) && decide (2 * (m:Int) < B)):=
 rfl
lemma fQi (a:List Int) (B:Int) (b:List R) (c:List Int):
 dtv a B b c=(chc B B a && fin B (run a b c)):=rfl
end Sound
lemma iYo (env a:List Int) (B:Int) (k:List R) (n:List Int) (h:All env k)
  (p:env.length=a.length) (r:dtv a B k n=true):False:=by
 rw[fQi] at r
 simp only[Bool.and_eq_true] at r
 obtain⟨hgeo,hfin⟩ := r
 have o:=f3l a k n
 have l:=f3k a k n
 have q:=fOZ env a k n h
 generalize hr:run a k n=t at hfin o l q
 obtain⟨V,m,ok⟩ := t
 rw[i8i] at hfin
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hfin
 obtain⟨⟨⟨hok',bUu⟩,hVm⟩,hB⟩ := hfin
 have u:=q hok'
 simp only at o l
 have v:-V<=(m:Int):=hVm
 have e:=fTh B a B hgeo
 generalize hf:biU k n=f at o l u
 cases f with
 | nil=>simp only[dot] at o;omega
 | cons c g=>
  rw[b0h] at l
  have d:V=c + dot g a:=by rw[o,dot,mul_one]
  have b:=fqG B a.length g B 1
  rw[mul_one] at b
  have s:dot g a=B * dot g (aBn B a.length 1):=by
   rw[<- b];exact congrArg (dot g) e
  rw[s] at d
  have w:=hUM B (dot g (aBn B a.length 1)) c m hB l.1 (by rw[<- d];omega)
  have j:=hJg B m hB a.length g l.2 w env p
  rw[dot,mul_one,j,add_zero] at u
  rw[w,mul_zero,add_zero] at d
  omega
lemma mgU (env a:List Int) (B:Int) (c:List R) (d:List Int) (h:All env c)
  (b:env.length=a.length) (e:dtv a B c d=true):False:=
 iYo env a B c d h b e
noncomputable def bEX (B:Int) (n:Nat) (p:Int):List Int:=
 @Nat.rec (fun _=>Int->List Int) (fun _=>[]) (fun _ a p=>p::a (Int.mul p B)) n p
lemma hLc (B:Int): ∀ (n:Nat) (p:Int),(bEX B n p).length=n
 | 0,_=>rfl
 | n + 1,p=>by
  show (p::bEX B n (Int.mul p B)).length=n + 1
  rw[List.length_cons,hLc B n]
lemma iaI (env:List Int) (N:Nat) (B:Int) (b:List R) (c:List Int)
  (h:All env b) (a:env.length=N)
  (d:dtv (bEX B N B) B b c=true):False:=
 mgU env (bEX B N B) B b c h (by rw[hLc];exact a) d
structure C where
 rs:List R
 ws:List Int
section FastOKC
private abbrev c4y:=Nat->Int
private abbrev dKA:=c4y->Int
private def gAo (x:c4y):c4y:=fun i=>x (i + 1)
private noncomputable def b1m (env:List Int):c4y
 | 0=>1
 | i + 1=>get env i
private inductive azo (B:Int):Int->Int->dKA->Prop
 | done {r:Int} (h:0<=r):azo B 0 r (fun _=>0)
 | put {p r:Int} {f:dKA} (a:Int) (ha: |a| <= r) (h:azo B p r f):
  azo B (a + B * p) r (fun x=>a * x 0 + f (gAo x))
private lemma azo.weaken {B p r s f} (u:azo B p r f) (h:r<=s):azo B p s f:=by
 induction u with
 | done hn=>exact .done (hn.trans h)
 | put a ha _ ih=>exact .put a (ha.trans h) (ih h)
private lemma azo.total {B p q r t f g} (u:azo B p r f) (v:azo B q t g):
  azo B (p + q) (r + t) (fun x=>f x + g x):=by
 induction u generalizing q g t with
 | done h=>
  simp only[zero_add]
  exact v.weaken (le_add_of_nonneg_left h)
 | @put p r f a ha u ih=>
  cases v with
  | done ht=>
   simp only[add_zero]
   exact(azo.put a ha u).weaken (le_add_of_nonneg_right ht)
  | @put q t g b hb v=>
   have h:=azo.put (a + b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v)
   rw[show a + B * p + (b + B * q)=a + b + B * (p + q) by ring]
   convert h using 1
   funext x;ring
private lemma azo.scale {B p r f} (k:Int) (u:azo B p r f):
  azo B (k * p) (|k| * r) (fun x=>k * f x):=by
 induction u with
 | done h=>
  simp only[mul_zero]
  exact .done (mul_nonneg (abs_nonneg _) h)
 | @put p r f a ha _ ih=>
  have h:=azo.put (k * a) (by rw[abs_mul];exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
  rw[show k * (a + B * p)=k * a + B * (k * p) by ring]
  convert h using 1
  funext x;ring
private lemma azo.zero {B p r f} (u:azo B p r f) (j:0 < B) (bound:r < B)
  (b:p=0) (x:c4y):f x=0:=by
 induction u generalizing x with
 | done=>rfl
 | @put p r f a ha _ ih=>
  have t:=abs_lt.mp (lt_of_le_of_lt ha bound)
  have z:a=0/\p=0:=by
   have h:B * p=-a:=by linarith
   have c:p=0:=by
    by_contra g
    rcases lt_or_gt_of_ne g with e | d
    ·nlinarith
    ·nlinarith
   subst c;exact⟨by linarith,rfl⟩
  simp only[z.1,zero_mul,zero_add]
  exact ih bound z.2 _
private lemma azo.atom (B c:Int):azo B c |c| (fun x=>c * x 0):=by
 simpa using azo.put (B:=B) c le_rfl (.done (abs_nonneg _))
private lemma azo.coeff (B:Int): ∀ i:Nat,azo B (B^i) 1 (fun x=>x i)
 | 0=>by
  have a:=azo.put (B:=B) 1 (show |(1:Int)| <= 1 by decide) (.done (by decide))
  simpa using a
 | i + 1=>by
  have a:=azo.put (B:=B) 0 (show |(0:Int)| <= 1 by decide) (azo.coeff B i)
  simpa [gAo,pow_succ'] using a
private structure ZN3 where
 p:Nat
 n:Nat
 r:Nat
private noncomputable def asG (sh:Nat) (e:E):ZN3:=
  @E.rec (fun _=>ZN3)
    (fun i=>⟨Nat.shiftLeft 1 (Nat.mul sh (Nat.succ i)),0,1⟩)
    (fun c=> @Int.casesOn (fun _=>ZN3) c
      (fun m=>⟨m,0,m⟩)
      (fun m=>let h:=Nat.succ m;⟨0,h,h⟩))
    (fun _ _ a b=> @ZN3.casesOn (fun _=>ZN3) a fun f d g=>
      @ZN3.casesOn (fun _=>ZN3) b fun k j l=>
        ⟨Nat.add f k,Nat.add d j,Nat.add g l⟩)
    (fun _ _ a b=> @ZN3.casesOn (fun _=>ZN3) a fun f d g=>
      @ZN3.casesOn (fun _=>ZN3) b fun k j l=>
        ⟨Nat.add f j,Nat.add d k,Nat.add g l⟩)
    (fun c _ a=> @Int.casesOn (fun _=>ZN3) c
      (fun m=> @ZN3.casesOn (fun _=>ZN3) a fun f d g=>⟨Nat.mul m f,Nat.mul m d,Nat.mul m g⟩)
      (fun m=>let h:=Nat.succ m; @ZN3.casesOn (fun _=>ZN3) a fun f d g=>⟨Nat.mul h d,Nat.mul h f,Nat.mul h g⟩))
    (fun _ c a=> @Int.casesOn (fun _=>ZN3) c
      (fun m=> @ZN3.casesOn (fun _=>ZN3) a fun f d g=>⟨Nat.mul m f,Nat.mul m d,Nat.mul m g⟩)
      (fun m=>let h:=Nat.succ m; @ZN3.casesOn (fun _=>ZN3) a fun f d g=>⟨Nat.mul h d,Nat.mul h f,Nat.mul h g⟩))
    (fun _ a=> @ZN3.casesOn (fun _=>ZN3) a fun f d g=>⟨d,f,g⟩)
    e
private noncomputable def a3a (sh:Nat) (r:R):ZN3:=
  @R.casesOn (fun _=>ZN3) r
    (fun a b=> @ZN3.casesOn (fun _=>ZN3) (asG sh a) fun d c e=>
      @ZN3.casesOn (fun _=>ZN3) (asG sh b) fun g f h=>
        ⟨Nat.add d f,Nat.add c g,Nat.add e h⟩)
    (fun a b=> @ZN3.casesOn (fun _=>ZN3) (asG sh a) fun d c e=>
      @ZN3.casesOn (fun _=>ZN3) (asG sh b) fun g f h=>
        ⟨Nat.succ (Nat.add d f),Nat.add c g,Nat.succ (Nat.add e h)⟩)
    (fun a b=> @ZN3.casesOn (fun _=>ZN3) (asG sh a) fun d c e=>
      @ZN3.casesOn (fun _=>ZN3) (asG sh b) fun g f h=>
        ⟨Nat.add g c,Nat.add f d,Nat.add e h⟩)
    (fun a b=> @ZN3.casesOn (fun _=>ZN3) (asG sh a) fun d c e=>
      @ZN3.casesOn (fun _=>ZN3) (asG sh b) fun g f h=>
        ⟨Nat.succ (Nat.add g c),Nat.add f d,Nat.succ (Nat.add e h)⟩)
    (fun a b=> @ZN3.casesOn (fun _=>ZN3) (asG sh a) fun d c e=>
      @ZN3.casesOn (fun _=>ZN3) (asG sh b) fun g f h=>
        ⟨Nat.add d f,Nat.add c g,Nat.add e h⟩)
private def cie (env:List Int) (B v a:Int):Prop:=
 ∃ f:dKA,azo B v a f/\f (b1m env)<=0
private lemma i76 (sh i:Nat):asG sh (.v i)=⟨Nat.shiftLeft 1 (Nat.mul sh (Nat.succ i)),0,1⟩ := rfl
private lemma i75 (sh:Nat) (c:Int):asG sh (.k c)= @Int.casesOn (fun _=>ZN3) c (fun m=>⟨m,0,m⟩) (fun m=>let a:=Nat.succ m;⟨0,a,a⟩):=rfl
private lemma iMC (sh:Nat) (a b:E):asG sh (.add a b)=
    @ZN3.casesOn (fun _=>ZN3) (asG sh a) (fun d c e=>
      @ZN3.casesOn (fun _=>ZN3) (asG sh b) fun g f h=>⟨Nat.add d g,Nat.add c f,Nat.add e h⟩):=rfl
private lemma iMF (sh:Nat) (a b:E):asG sh (.sub a b)=
    @ZN3.casesOn (fun _=>ZN3) (asG sh a) (fun d c e=>
      @ZN3.casesOn (fun _=>ZN3) (asG sh b) fun g f h=>⟨Nat.add d f,Nat.add c g,Nat.add e h⟩):=rfl
private lemma iMD (sh:Nat) (c:Int) (a:E):asG sh (.mul c a)=
 @Int.casesOn (fun _=>ZN3) c
  (fun m=> @ZN3.casesOn (fun _=>ZN3) (asG sh a) fun d b e=>⟨Nat.mul m d,Nat.mul m b,Nat.mul m e⟩)
  (fun m=>let f:=Nat.succ m; @ZN3.casesOn (fun _=>ZN3) (asG sh a) fun d b e=>⟨Nat.mul f b,Nat.mul f d,Nat.mul f e⟩):=rfl
private lemma iFJ (sh:Nat) (a:E) (c:Int):asG sh (.mulr a c)=
 @Int.casesOn (fun _=>ZN3) c
  (fun m=> @ZN3.casesOn (fun _=>ZN3) (asG sh a) fun d b e=>⟨Nat.mul m d,Nat.mul m b,Nat.mul m e⟩)
  (fun m=>let f:=Nat.succ m; @ZN3.casesOn (fun _=>ZN3) (asG sh a) fun d b e=>⟨Nat.mul f b,Nat.mul f d,Nat.mul f e⟩):=rfl
private lemma iME (sh:Nat) (a:E):asG sh (.neg a)=
 @ZN3.casesOn (fun _=>ZN3) (asG sh a) (fun c b d=>⟨b,c,d⟩):=rfl
private lemma aZo (env:List Int) (sh:Nat): ∀ e:E,
  ∃ f:dKA,azo ((2:Int)^sh) ((asG sh e).p-(asG sh e).n) (asG sh e).r f /\
   f (b1m env)=den env e
 | .v i=>by
  rw[i76]
  refine⟨fun x=>x (i + 1), ?_,rfl⟩
  change azo ((2:Int)^sh) (((1 <<< (sh * (i + 1)):Nat):Int)-(0:Nat)) (1:Nat) _
  rw[Nat.shiftLeft_eq,one_mul,Nat.cast_zero,sub_zero,Nat.cast_one,Nat.cast_pow,pow_mul]
  exact azo.coeff ((2:Int)^sh) (i + 1)
 | .k c=>by
  rw[i75]
  cases c with
  | ofNat m=>
   refine⟨fun x=>(m:Int) * x 0, ?_,by simp[den,b1m]⟩
   change azo ((2:Int)^sh) ((m:Int)-(0:Nat)) (m:Nat) _
   simpa using azo.atom ((2:Int)^sh) (m:Int)
  | negSucc m=>
   refine⟨fun x=>(Int.negSucc m) * x 0, ?_,by simp[den,b1m]⟩
   change azo ((2:Int)^sh) ((0:Nat)-((Nat.succ m:Nat):Int)) ((Nat.succ m:Nat):Int) _
   have h:=azo.atom ((2:Int)^sh) (Int.negSucc m)
   rw[abs_of_neg (Int.negSucc_lt_zero m)] at h
   convert h using 1
   ·rw[Int.negSucc_eq];push_cast;ring
   ·rw[Int.negSucc_eq];push_cast;ring
 | .add a b=>by
  obtain⟨fa,hfa,eva⟩ := aZo env sh a
  obtain⟨fb,hfb,evb⟩ := aZo env sh b
  rw[iMC]
  cases h1:asG sh a with | mk ap an ar=>
  cases h2:asG sh b with | mk bp bn br=>
  rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
  refine⟨fun x=>fa x + fb x, ?_,by simp[den,eva,evb]⟩
  convert hfa.total hfb using 1<;>simp only[Nat.add_eq,Nat.cast_add]<;>ring
 | .sub a b=>by
  obtain⟨fa,hfa,eva⟩ := aZo env sh a
  obtain⟨fb,hfb,evb⟩ := aZo env sh b
  rw[iMF]
  cases h1:asG sh a with | mk ap an ar=>
  cases h2:asG sh b with | mk bp bn br=>
  rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
  refine⟨fun x=>fa x + (-1) * fb x, ?_,by simp[den,eva,evb];ring⟩
  convert hfa.total (hfb.scale (-1)) using 1<;>simp only[Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul]<;>ring
 | .mul c a=>by
  obtain⟨fa,hfa,eva⟩ := aZo env sh a
  rw[iMD]
  cases h1:asG sh a with | mk ap an ar=>
  rw[h1] at hfa;dsimp only at hfa
  cases c with
  | ofNat m=>
   dsimp only
   refine⟨fun x=>(m:Int) * fa x, ?_,by simp[den,eva]⟩
   convert hfa.scale (m:Int) using 1
   ·simp only[Nat.mul_eq,Nat.cast_mul];ring
   ·simp only[Nat.mul_eq,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg m)]
  | negSucc m=>
   dsimp only
   refine⟨fun x=>Int.negSucc m * fa x, ?_,by simp[den,eva]⟩
   convert hfa.scale (Int.negSucc m) using 1
   ·simp only[Nat.mul_eq,Nat.cast_mul,Int.negSucc_eq];push_cast;ring
   ·rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq];simp only[Nat.mul_eq,Nat.cast_mul];push_cast;ring
 | .mulr a c=>by
  obtain⟨fa,hfa,eva⟩ := aZo env sh a
  rw[iFJ]
  cases h1:asG sh a with | mk ap an ar=>
  rw[h1] at hfa;dsimp only at hfa
  cases c with
  | ofNat m=>
   dsimp only
   refine⟨fun x=>(m:Int) * fa x, ?_,by simp[den,eva,mul_comm]⟩
   convert hfa.scale (m:Int) using 1
   ·simp only[Nat.mul_eq,Nat.cast_mul];ring
   ·simp only[Nat.mul_eq,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg m)]
  | negSucc m=>
   dsimp only
   refine⟨fun x=>Int.negSucc m * fa x, ?_,by simp[den,eva,mul_comm]⟩
   convert hfa.scale (Int.negSucc m) using 1
   ·simp only[Nat.mul_eq,Nat.cast_mul,Int.negSucc_eq];push_cast;ring
   ·rw[abs_of_neg (Int.negSucc_lt_zero m),Int.negSucc_eq];simp only[Nat.mul_eq,Nat.cast_mul];push_cast;ring
 | .neg a=>by
  obtain⟨fa,hfa,eva⟩ := aZo env sh a
  rw[iME]
  cases h1:asG sh a with | mk ap an ar=>
  rw[h1] at hfa;dsimp only at hfa ⊢
  refine⟨fun x=>(-1) * fa x, ?_,by simp[den,eva]⟩
  convert hfa.scale (-1) using 1<;>simp[abs_neg,abs_one]<;>ring
private lemma iI3 {env:List Int} {sh:Nat} {r:R} (d:bx2 env r):
    cie env ((2:Int)^sh) ((a3a sh r).p-(a3a sh r).n) (a3a sh r).r:=by
  cases r with
  | le a b=>
    obtain⟨fa,hfa,eva⟩ := aZo env sh a;obtain⟨fb,hfb,evb⟩ := aZo env sh b
    dsimp only[a3a];cases h1:asG sh a;cases h2:asG sh b
    rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
    refine⟨fun x=>fa x + (-1) * fb x, ?_, ?_⟩
    ·convert hfa.total (hfb.scale (-1)) using 1<;>simp only[Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul]<;>ring
    ·change den env a<=den env b at d;linarith
  | lt a b=>
    obtain⟨fa,hfa,eva⟩ := aZo env sh a;obtain⟨fb,hfb,evb⟩ := aZo env sh b
    dsimp only[a3a];cases h1:asG sh a;cases h2:asG sh b
    rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
    refine⟨fun x=>(fa x + (-1) * fb x) + 1 * x 0, ?_, ?_⟩
    · convert (hfa.total (hfb.scale (-1))).total (azo.atom ((2:Int)^sh) 1) using 1
      ·simp only[Nat.succ_eq_add_one,Nat.add_eq,Nat.cast_add,Nat.cast_one];ring
      · have c: |(1:Int)| = 1:=by decide
        simp only[Nat.succ_eq_add_one,Nat.add_eq,Nat.cast_add,Nat.cast_one,abs_neg,abs_one,one_mul,c];try ring
    ·simp only[b1m,eva,evb];change den env a < den env b at d;omega
  | ge a b=>
    obtain⟨fa,hfa,eva⟩ := aZo env sh a;obtain⟨fb,hfb,evb⟩ := aZo env sh b
    dsimp only[a3a];cases h1:asG sh a;cases h2:asG sh b
    rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
    refine⟨fun x=>fb x + (-1) * fa x, ?_, ?_⟩
    ·convert hfb.total (hfa.scale (-1)) using 1<;>simp only[Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul]<;>ring
    ·change den env a>=den env b at d;linarith
  | gt a b=>
    obtain⟨fa,hfa,eva⟩ := aZo env sh a;obtain⟨fb,hfb,evb⟩ := aZo env sh b
    dsimp only[a3a];cases h1:asG sh a;cases h2:asG sh b
    rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
    refine⟨fun x=>(fb x + (-1) * fa x) + 1 * x 0, ?_, ?_⟩
    · convert (hfb.total (hfa.scale (-1))).total (azo.atom ((2:Int)^sh) 1) using 1
      ·simp only[Nat.succ_eq_add_one,Nat.add_eq,Nat.cast_add,Nat.cast_one];ring
      · have c: |(1:Int)| = 1:=by decide
        simp only[Nat.succ_eq_add_one,Nat.add_eq,Nat.cast_add,Nat.cast_one,abs_neg,abs_one,one_mul,c];try ring
    ·simp only[b1m,eva,evb];change den env a > den env b at d;omega
  | eq a b=>
    obtain⟨fa,hfa,eva⟩ := aZo env sh a;obtain⟨fb,hfb,evb⟩ := aZo env sh b
    dsimp only[a3a];cases h1:asG sh a;cases h2:asG sh b
    rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
    refine⟨fun x=>fa x + (-1) * fb x, ?_, ?_⟩
    ·convert hfa.total (hfb.scale (-1)) using 1<;>simp only[Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul]<;>ring
    ·change den env a=den env b at d;linarith
private lemma iI2 {env:List Int} {sh:Nat} {r:R} (d:bx2 env r) (c:isEq r=true):
  cie env ((2:Int)^sh) ((a3a sh r).n-(a3a sh r).p) (a3a sh r).r:=by
 cases r with
 | le _ _ | lt _ _ | ge _ _ | gt _ _=>cases c
 | eq a b=>
  obtain⟨fa,hfa,eva⟩ := aZo env sh a;obtain⟨fb,hfb,evb⟩ := aZo env sh b
  dsimp only[a3a];cases h1:asG sh a;cases h2:asG sh b
  rw[h1] at hfa;rw[h2] at hfb;dsimp only at hfa hfb ⊢
  refine⟨fun x=>fb x + (-1) * fa x, ?_, ?_⟩
  ·convert hfb.total (hfa.scale (-1)) using 1<;>simp only[Nat.add_eq,Nat.cast_add,abs_neg,abs_one,one_mul]<;>ring
  ·change den env a=den env b at d;linarith
private lemma fRG {env:List Int} {B:Int} {p a b k d c e:Nat}
    (f:cie env B ((p:Int)-a) b) (g:cie env B ((d:Int)-c) e):
    cie env B (((Nat.add p (Nat.mul k d):Nat):Int)-(Nat.add a (Nat.mul k c):Nat))
      (Nat.add b (Nat.mul k e):Nat):=by
  obtain⟨fc,hfc,Vi⟩ := f;obtain⟨fr,hfr,ufr⟩ := g
  refine⟨fun x=>fc x + (k:Int) * fr x, ?_, ?_⟩
  · convert hfc.total (hfr.scale (k:Int)) using 1
    ·simp only[Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul];ring
    ·simp only[Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,abs_of_nonneg (Int.natCast_nonneg k)]
  ·exact add_nonpos Vi (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) ufr)
private def dzU (a c b m:Nat):Bool:=
 Nat.ble (Nat.add b 1) c && Nat.ble (Nat.add m c) (Nat.add b a)
private lemma fEv {env:List Int} {sh e d m:Nat}
  (l:cie env ((2:Int)^sh) ((e:Int)-d) m)
  (h:dzU (Nat.sub (Nat.shiftLeft 1 sh) 1) e d m=true):False:=by
 have k:(0:Int) < (2:Int)^sh:=by positivity
 have g:((Nat.sub (Nat.shiftLeft 1 sh) 1:Nat):Int)=(2:Int)^sh-1:=by
  have j:1<=(1 <<< sh:Nat):=by rw[Nat.shiftLeft_eq,one_mul];exact Nat.one_le_two_pow
  change (((1 <<< sh)-1:Nat):Int)=(2:Int)^sh-1
  rw[Nat.cast_sub j,Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
 obtain⟨f,hf,uf⟩ := l
 unfold dzU at h
 simp only[Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at h
 have c:(0:Int) < (e:Int)-d:=by omega
 have a:(m:Int) + |(e:Int)-d| < (2:Int)^sh:=by rw[abs_of_pos c];omega
 have n:=hf.total ((azo.atom ((2:Int)^sh) ((e:Int)-d)).scale (-1))
 have b:=n.zero k (by simpa [abs_neg,abs_one] using a) (by ring) (b1m env)
 simp only[b1m,mul_one] at b
 linarith
private noncomputable def cBQ (sh d:Nat) (l:List R):List Int->Nat->Nat->Nat->Bool:=
  @List.rec R (fun _=>List Int->Nat->Nat->Nat->Bool)
    (fun _ c b m=>dzU d c b m)
    (fun r _ e n c b m=>
      @List.casesOn Int (fun _=>Bool) n (dzU d c b m) fun w a=>
        @Int.casesOn (fun _=>Bool) w
          (fun k=> @Bool.casesOn (fun _=>Bool) (Nat.beq k 0)
            (@ZN3.casesOn (fun _=>Bool) (a3a sh r) fun h g j=>
              e a (Nat.add c (Nat.mul k h)) (Nat.add b (Nat.mul k g)) (Nat.add m (Nat.mul k j)))
            (e a c b m))
          (fun k=> @Bool.casesOn (fun _=>Bool) (isEq r) false
            (let f:=Nat.succ k
             @ZN3.casesOn (fun _=>Bool) (a3a sh r) fun h g j=>
               e a (Nat.add c (Nat.mul f g)) (Nat.add b (Nat.mul f h)) (Nat.add m (Nat.mul f j)))))
    l
private lemma cPK {env:List Int} {sh:Nat}:
    ∀ (rs:List R) (ws:List Int) (vp vn m:Nat),
      All env rs->cie env ((2:Int)^sh) ((vp:Int)-vn) m ->
      cBQ sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws vp vn m=true->False
  | [],_,vp,vn,m,_,hc,hok=>fEv hc hok
  | _::_,[],vp,vn,m,_,hc,hok=>fEv hc hok
  | r::rs,w::ws,vp,vn,m,⟨hr,hrs⟩,hc,hok=>by
    cases w with
    | ofNat k=>
      change (@Bool.casesOn (fun _=>Bool) (Nat.beq k 0)
        (@ZN3.casesOn (fun _=>Bool) (a3a sh r) fun c b d=>
          cBQ sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws (Nat.add vp (Nat.mul k c)) (Nat.add vn (Nat.mul k b)) (Nat.add m (Nat.mul k d)))
        (cBQ sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws vp vn m))=true at hok
      cases hk:Nat.beq k 0 with
      | true=>rw[hk] at hok;exact cPK rs ws vp vn m hrs hc hok
      | false=>
        rw[hk] at hok
        have a:=iI3 (sh:=sh) hr
        cases hv:a3a sh r with
        | mk c b d=>
          rw[hv] at hok a
          exact cPK rs ws _ _ _ hrs (fRG hc a) hok
    | negSucc k=>
      change (@Bool.casesOn (fun _=>Bool) (isEq r) false
        (let e:=Nat.succ k
         @ZN3.casesOn (fun _=>Bool) (a3a sh r) fun c b d=>
           cBQ sh (Nat.sub (Nat.shiftLeft 1 sh) 1) rs ws (Nat.add vp (Nat.mul e b)) (Nat.add vn (Nat.mul e c)) (Nat.add m (Nat.mul e d))))=true at hok
      cases heq:isEq r with
      | false=>rw[heq] at hok;cases hok
      | true=>
        rw[heq] at hok;dsimp only at hok
        have a:=iI2 (sh:=sh) hr heq
        cases hv:a3a sh r with
        | mk c b d=>
          rw[hv] at hok a
          exact cPK rs ws _ _ _ hrs (fRG hc a) hok
def shB (n:Nat):Nat:=
 if n<=10 then 31 else if 22<=n then 25 else 56
noncomputable def okC (n:Nat) (c:C):Bool:=
 let a:=shB n
 @C.casesOn (fun _=>Bool) c (fun b d=>cBQ a (Nat.sub (Nat.shiftLeft 1 a) 1) b d 0 0 0)
noncomputable def ajP (n:Nat) (a:List C):Bool:=
 @List.rec C (fun _=>Bool) true (fun c _ b=>okC n c && b) a
def cEB:C:=⟨[.le (.k 1) (.k 0)],[1]⟩
@[reducible] noncomputable def getC (cs:List C) (i:Nat):C:=
 @List.rec C (fun _=>Nat->C) (fun _=>cEB)
  (fun c _ a i=> @Nat.casesOn (fun _=>C) i c (fun j=>a j)) cs i
lemma k4l (B:Int) (m:Nat): ∀ p:Int,chc B p (bEX B m p)=true:=by
 induction m with
 | zero=>intro p;rfl
 | succ m ih=>
  intro p
  show (decide (p=p) && chc B (Int.mul p B) (bEX B m (Int.mul p B)))=true
  rw[ih];simp
lemma iNJ (n:Nat):okC n cEB=true:=by
 unfold okC shB cEB
 split_ifs<;>rfl
lemma fTw (n:Nat): ∀ (cs:List C) (i:Nat),ajP n cs=true->okC n (getC cs i)=true
 | [],_,_=>iNJ n
 | c::cs,i,h=>by
  have a:(okC n c && ajP n cs)=true:=h
  rw[Bool.and_eq_true] at a
  cases i with
  | zero=>exact a.1
  | succ j=>exact fTw n cs j a.2
lemma iYp (env:List Int) (n:Nat) (a:List C) (h:ajP n a=true) (i:Nat)
  (c:All env (getC a i).rs) (_hlen:env.length=n):False:=by
 have b:=fTw n a i h
 revert c b
 cases getC a i with
 | mk rs ws=>
  intro c b
  exact cPK rs ws 0 0 0 c ⟨fun _=>0, .done le_rfl,le_rfl⟩ b
def shW (k:Nat):Nat:=
 match k with
 | 0=>56
 | 1=>120
 | 2=>192
 | 3=>280
 | _=>400
noncomputable def dgA (k:Nat) (c:C):Bool:=
 let a:=shW k
 @C.casesOn (fun _=>Bool) c (fun b d=>cBQ a (Nat.sub (Nat.shiftLeft 1 a) 1) b d 0 0 0)
noncomputable def bQm (k:Nat) (a:List C):Bool:=
 @List.rec C (fun _=>Bool) true (fun c _ b=>dgA k c && b) a
lemma iG4 (k:Nat):dgA k cEB=true:=by
 unfold dgA shW cEB
 rcases k with _ | _ | _ | _ | _<;>rfl
lemma fQO (k:Nat): ∀ (cs:List C) (i:Nat),bQm k cs=true->dgA k (getC cs i)=true
 | [],_,_=>iG4 k
 | c::cs,i,h=>by
  have a:(dgA k c && bQm k cs)=true:=h
  rw[Bool.and_eq_true] at a
  cases i with
  | zero=>exact a.1
  | succ j=>exact fQO k cs j a.2
lemma iOG (env:List Int) (k:Nat) (a:List C) (h:bQm k a=true) (i:Nat)
  (c:All env (getC a i).rs):False:=by
 have b:=fQO k a i h
 revert c b
 cases getC a i with
 | mk rs ws=>
  intro c b
  exact cPK rs ws 0 0 0 c ⟨fun _=>0, .done le_rfl,le_rfl⟩ b
end FastOKC
@[reducible] noncomputable def ApplyRows (env:List Int) (rs:List R):Prop:=
 @List.rec R (fun _=>Prop) False (fun r _ ih=>bx2 env r->ih) rs
lemma cQB (env:List Int) (c:List R) (a:All env c->False):
  ApplyRows env c:=by
 induction c with
 | nil=>exact a True.intro
 | cons r c ih=>
  change bx2 env r->ApplyRows env c
  exact fun h=>ih (fun b=>a ⟨h,b⟩)
lemma btv (env:List Int) (n:Nat) (b:List C) (h:ajP n b=true) (i:Nat)
  (a:env.length=n):ApplyRows env (getC b i).rs:=
 cQB env _ (fun c=>iYp env n b h i c a)
lemma cTt (env:List Int) (k:Nat) (a:List C) (h:bQm k a=true) (i:Nat):
  ApplyRows env (getC a i).rs:=
 cQB env _ (fun b=>iOG env k a h i b)
lemma f1 {x0:Int} {a:List C} (h:ajP 1 a=true) (i:Nat):
  ApplyRows [x0] (getC a i).rs:=
 btv [x0] 1 a h i rfl
lemma f2 {x0 x1:Int} {a:List C} (h:ajP 2 a=true) (i:Nat):
  ApplyRows [x0,x1] (getC a i).rs:=
 btv [x0,x1] 2 a h i rfl
lemma f3 {x0 x1 x2:Int} {a:List C} (h:ajP 3 a=true) (i:Nat):
  ApplyRows [x0,x1,x2] (getC a i).rs:=
 btv [x0,x1,x2] 3 a h i rfl
lemma f4 {x0 x1 x2 x3:Int} {a:List C} (h:ajP 4 a=true) (i:Nat):
  ApplyRows [x0,x1,x2,x3] (getC a i).rs:=
 btv [x0,x1,x2,x3] 4 a h i rfl
lemma f5 {x0 x1 x2 x3 x4:Int} {a:List C} (h:ajP 5 a=true) (i:Nat):
  ApplyRows [x0,x1,x2,x3,x4] (getC a i).rs:=
 btv [x0,x1,x2,x3,x4] 5 a h i rfl
lemma f6 {x0 x1 x2 x3 x4 x5:Int} {a:List C} (h:ajP 6 a=true) (i:Nat):
  ApplyRows [x0,x1,x2,x3,x4,x5] (getC a i).rs:=
 btv [x0,x1,x2,x3,x4,x5] 6 a h i rfl
lemma f7 {x0 x1 x2 x3 x4 x5 x6:Int} {a:List C} (h:ajP 7 a=true) (i:Nat):
  ApplyRows [x0,x1,x2,x3,x4,x5,x6] (getC a i).rs:=
 btv [x0,x1,x2,x3,x4,x5,x6] 7 a h i rfl
lemma f8 {x0 x1 x2 x3 x4 x5 x6 x7:Int} {a:List C} (h:ajP 8 a=true) (i:Nat):
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7] (getC a i).rs:=
 btv [x0,x1,x2,x3,x4,x5,x6,x7] 8 a h i rfl
lemma f9 {x0 x1 x2 x3 x4 x5 x6 x7 x8:Int} {a:List C} (h:ajP 9 a=true) (i:Nat):
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8] (getC a i).rs:=
 btv [x0,x1,x2,x3,x4,x5,x6,x7,x8] 9 a h i rfl
lemma f11 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:Int} {a:List C} (h:ajP 11 a=true) (i:Nat):
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] (getC a i).rs:=
 btv [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] 11 a h i rfl
