import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option Elab.async false
set_option linter.all false
section UnitJRank65
set_option maxHeartbeats 9000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.J65
open Polynomial Fq ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
lemma jU5(η:BF64 →+* F):
 ((linear η abF)*(linear η abh)^2*(linear η Cz)^4).coeff 112=η (iU 12920366921436690840) /\
 ((linear η abF)*(linear η abh)^2*(linear η Cz)^4).coeff 104=η (iU 15065229610042406734) /\
 ((linear η abF)*(linear η abh)^2*(linear η Cz)^4).coeff 88=η (iU 18390192833814450996) /\
 ((linear η abF)*(linear η abh)^2*(linear η Cz)^4).coeff 100=η (iU 6158588192623893190) /\
 ((linear η abF)*(linear η abh)^2*(linear η Cz)^4).coeff 84=η (iU 11145544052601001971):=by
 have n:((linear η abF)).coeff 4=η ((Gg abF 2)):=by
  exact uek η abF 2
 have o:((linear η abF)).coeff 8=η ((Gg abF 3)):=by
  exact uek η abF 3
 have f:((linear η abF)).coeff 16=η ((Gg abF 4)):=by
  exact uek η abF 4
 have g:((linear η abF)).coeff 32=η ((Gg abF 5)):=by
  exact uek η abF 5
 have b:((linear η abF)).coeff 64=η ((Gg abF 6)):=by
  exact uek η abF 6
 have k:((linear η abh)^2).coeff 4=η ((Gg abh 1)^2):=by
  have m:=QB (linear η abh) (2^1) 1
  rw[uek,<-map_pow] at m
  exact m
 have l:((linear η abh)^2).coeff 8=η ((Gg abh 2)^2):=by
  have m:=QB (linear η abh) (2^2) 1
  rw[uek,<-map_pow] at m
  exact m
 have d:((linear η abh)^2).coeff 16=η ((Gg abh 3)^2):=by
  have m:=QB (linear η abh) (2^3) 1
  rw[uek,<-map_pow] at m
  exact m
 have e:((linear η abh)^2).coeff 32=η ((Gg abh 4)^2):=by
  have m:=QB (linear η abh) (2^4) 1
  rw[uek,<-map_pow] at m
  exact m
 have a:((linear η abh)^2).coeff 64=η ((Gg abh 5)^2):=by
  have m:=QB (linear η abh) (2^5) 1
  rw[uek,<-map_pow] at m
  exact m
 have p:((linear η Cz)^4).coeff 4=η ((Gg Cz 0)^4):=by
  have m:=QB (linear η Cz) (2^0) 2
  rw[uek,<-map_pow] at m
  exact m
 have q:((linear η Cz)^4).coeff 8=η ((Gg Cz 1)^4):=by
  have m:=QB (linear η Cz) (2^1) 2
  rw[uek,<-map_pow] at m
  exact m
 have h:((linear η Cz)^4).coeff 16=η ((Gg Cz 2)^4):=by
  have m:=QB (linear η Cz) (2^2) 2
  rw[uek,<-map_pow] at m
  exact m
 have j:((linear η Cz)^4).coeff 32=η ((Gg Cz 3)^4):=by
  have m:=QB (linear η Cz) (2^3) 2
  rw[uek,<-map_pow] at m
  exact m
 have c:((linear η Cz)^4).coeff 64=η ((Gg Cz 4)^4):=by
  have m:=QB (linear η Cz) (2^4) 2
  rw[uek,<-map_pow] at m
  exact m
 refine⟨?_,?_,?_,?_,?_⟩
 ·rw[diT (ueW η abF) (show aa5 ((linear η abh)^2) from (ueW η abh).ad4 1) (show aa5 ((linear η Cz)^4) from (ueW η Cz).ad4 2)]
  simp only[f,g,b,d,e,a,h,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[diS (ueW η abF) (show aa5 ((linear η abh)^2) from (ueW η abh).ad4 1) (show aa5 ((linear η Cz)^4) from (ueW η Cz).ad4 2)]
  simp only[o,g,b,l,e,a,q,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[cVF (ueW η abF) (show aa5 ((linear η abh)^2) from (ueW η abh).ad4 1) (show aa5 ((linear η Cz)^4) from (ueW η Cz).ad4 2)]
  simp only[o,f,b,l,d,a,q,h,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[diR (ueW η abF) (show aa5 ((linear η abh)^2) from (ueW η abh).ad4 1) (show aa5 ((linear η Cz)^4) from (ueW η Cz).ad4 2)]
  simp only[n,g,b,k,e,a,p,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[cVE (ueW η abF) (show aa5 ((linear η abh)^2) from (ueW η abh).ad4 1) (show aa5 ((linear η Cz)^4) from (ueW η Cz).ad4 2)]
  simp only[n,f,b,k,d,a,p,h,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
lemma jU6(η:BF64 →+* F):
 ((linear η abF)*(linear η abh)^2*(linear η Cz)^2).coeff 112=η (iU 1420109269641760990) /\
 ((linear η abF)*(linear η abh)^2*(linear η Cz)^2).coeff 104=η (iU 12005945367384949897) /\
 ((linear η abF)*(linear η abh)^2*(linear η Cz)^2).coeff 88=η (iU 1981125913006896719) /\
 ((linear η abF)*(linear η abh)^2*(linear η Cz)^2).coeff 100=η (iU 7881385029005910825) /\
 ((linear η abF)*(linear η abh)^2*(linear η Cz)^2).coeff 84=η (iU 17454737284002287384):=by
 have n:((linear η abF)).coeff 4=η ((Gg abF 2)):=by
  exact uek η abF 2
 have o:((linear η abF)).coeff 8=η ((Gg abF 3)):=by
  exact uek η abF 3
 have f:((linear η abF)).coeff 16=η ((Gg abF 4)):=by
  exact uek η abF 4
 have g:((linear η abF)).coeff 32=η ((Gg abF 5)):=by
  exact uek η abF 5
 have b:((linear η abF)).coeff 64=η ((Gg abF 6)):=by
  exact uek η abF 6
 have k:((linear η abh)^2).coeff 4=η ((Gg abh 1)^2):=by
  have m:=QB (linear η abh) (2^1) 1
  rw[uek,<-map_pow] at m
  exact m
 have l:((linear η abh)^2).coeff 8=η ((Gg abh 2)^2):=by
  have m:=QB (linear η abh) (2^2) 1
  rw[uek,<-map_pow] at m
  exact m
 have d:((linear η abh)^2).coeff 16=η ((Gg abh 3)^2):=by
  have m:=QB (linear η abh) (2^3) 1
  rw[uek,<-map_pow] at m
  exact m
 have e:((linear η abh)^2).coeff 32=η ((Gg abh 4)^2):=by
  have m:=QB (linear η abh) (2^4) 1
  rw[uek,<-map_pow] at m
  exact m
 have a:((linear η abh)^2).coeff 64=η ((Gg abh 5)^2):=by
  have m:=QB (linear η abh) (2^5) 1
  rw[uek,<-map_pow] at m
  exact m
 have p:((linear η Cz)^2).coeff 4=η ((Gg Cz 1)^2):=by
  have m:=QB (linear η Cz) (2^1) 1
  rw[uek,<-map_pow] at m
  exact m
 have q:((linear η Cz)^2).coeff 8=η ((Gg Cz 2)^2):=by
  have m:=QB (linear η Cz) (2^2) 1
  rw[uek,<-map_pow] at m
  exact m
 have h:((linear η Cz)^2).coeff 16=η ((Gg Cz 3)^2):=by
  have m:=QB (linear η Cz) (2^3) 1
  rw[uek,<-map_pow] at m
  exact m
 have j:((linear η Cz)^2).coeff 32=η ((Gg Cz 4)^2):=by
  have m:=QB (linear η Cz) (2^4) 1
  rw[uek,<-map_pow] at m
  exact m
 have c:((linear η Cz)^2).coeff 64=η ((Gg Cz 5)^2):=by
  have m:=QB (linear η Cz) (2^5) 1
  rw[uek,<-map_pow] at m
  exact m
 refine⟨?_,?_,?_,?_,?_⟩
 ·rw[diT (ueW η abF) (show aa5 ((linear η abh)^2) from (ueW η abh).ad4 1) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[f,g,b,d,e,a,h,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[diS (ueW η abF) (show aa5 ((linear η abh)^2) from (ueW η abh).ad4 1) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[o,g,b,l,e,a,q,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[cVF (ueW η abF) (show aa5 ((linear η abh)^2) from (ueW η abh).ad4 1) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[o,f,b,l,d,a,q,h,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[diR (ueW η abF) (show aa5 ((linear η abh)^2) from (ueW η abh).ad4 1) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[n,g,b,k,e,a,p,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[cVE (ueW η abF) (show aa5 ((linear η abh)^2) from (ueW η abh).ad4 1) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[n,f,b,k,d,a,p,h,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
lemma jU7(η:BF64 →+* F):
 ((linear η abF)*(linear η abh)*(linear η Cz)^4).coeff 112=η (iU 515413194736627773) /\
 ((linear η abF)*(linear η abh)*(linear η Cz)^4).coeff 104=η (iU 14831537734566429823) /\
 ((linear η abF)*(linear η abh)*(linear η Cz)^4).coeff 88=η (iU 8723272026410266924) /\
 ((linear η abF)*(linear η abh)*(linear η Cz)^4).coeff 100=η (iU 13624262735580370923) /\
 ((linear η abF)*(linear η abh)*(linear η Cz)^4).coeff 84=η (iU 2818869037069284184):=by
 have m:((linear η abF)).coeff 4=η ((Gg abF 2)):=by
  exact uek η abF 2
 have n:((linear η abF)).coeff 8=η ((Gg abF 3)):=by
  exact uek η abF 3
 have f:((linear η abF)).coeff 16=η ((Gg abF 4)):=by
  exact uek η abF 4
 have g:((linear η abF)).coeff 32=η ((Gg abF 5)):=by
  exact uek η abF 5
 have b:((linear η abF)).coeff 64=η ((Gg abF 6)):=by
  exact uek η abF 6
 have k:((linear η abh)).coeff 4=η ((Gg abh 2)):=by
  exact uek η abh 2
 have l:((linear η abh)).coeff 8=η ((Gg abh 3)):=by
  exact uek η abh 3
 have d:((linear η abh)).coeff 16=η ((Gg abh 4)):=by
  exact uek η abh 4
 have e:((linear η abh)).coeff 32=η ((Gg abh 5)):=by
  exact uek η abh 5
 have a:((linear η abh)).coeff 64=η ((Gg abh 6)):=by
  exact uek η abh 6
 have o:((linear η Cz)^4).coeff 4=η ((Gg Cz 0)^4):=by
  have q:=QB (linear η Cz) (2^0) 2
  rw[uek,<-map_pow] at q
  exact q
 have p:((linear η Cz)^4).coeff 8=η ((Gg Cz 1)^4):=by
  have q:=QB (linear η Cz) (2^1) 2
  rw[uek,<-map_pow] at q
  exact q
 have h:((linear η Cz)^4).coeff 16=η ((Gg Cz 2)^4):=by
  have q:=QB (linear η Cz) (2^2) 2
  rw[uek,<-map_pow] at q
  exact q
 have j:((linear η Cz)^4).coeff 32=η ((Gg Cz 3)^4):=by
  have q:=QB (linear η Cz) (2^3) 2
  rw[uek,<-map_pow] at q
  exact q
 have c:((linear η Cz)^4).coeff 64=η ((Gg Cz 4)^4):=by
  have q:=QB (linear η Cz) (2^4) 2
  rw[uek,<-map_pow] at q
  exact q
 refine⟨?_,?_,?_,?_,?_⟩
 ·rw[diT (ueW η abF) (ueW η abh) (show aa5 ((linear η Cz)^4) from (ueW η Cz).ad4 2)]
  simp only[f,g,b,d,e,a,h,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[diS (ueW η abF) (ueW η abh) (show aa5 ((linear η Cz)^4) from (ueW η Cz).ad4 2)]
  simp only[n,g,b,l,e,a,p,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[cVF (ueW η abF) (ueW η abh) (show aa5 ((linear η Cz)^4) from (ueW η Cz).ad4 2)]
  simp only[n,f,b,l,d,a,p,h,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[diR (ueW η abF) (ueW η abh) (show aa5 ((linear η Cz)^4) from (ueW η Cz).ad4 2)]
  simp only[m,g,b,k,e,a,o,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[cVE (ueW η abF) (ueW η abh) (show aa5 ((linear η Cz)^4) from (ueW η Cz).ad4 2)]
  simp only[m,f,b,k,d,a,o,h,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
lemma jU8(η:BF64 →+* F):
 ((linear η abF)*(linear η abh)*(linear η Cz)^2).coeff 112=η (iU 4763782818202653922) /\
 ((linear η abF)*(linear η abh)*(linear η Cz)^2).coeff 104=η (iU 17995450015709424488) /\
 ((linear η abF)*(linear η abh)*(linear η Cz)^2).coeff 88=η (iU 9019956970791471461) /\
 ((linear η abF)*(linear η abh)*(linear η Cz)^2).coeff 100=η (iU 16964235535127383849) /\
 ((linear η abF)*(linear η abh)*(linear η Cz)^2).coeff 84=η (iU 16416434377726970570):=by
 have m:((linear η abF)).coeff 4=η ((Gg abF 2)):=by
  exact uek η abF 2
 have n:((linear η abF)).coeff 8=η ((Gg abF 3)):=by
  exact uek η abF 3
 have f:((linear η abF)).coeff 16=η ((Gg abF 4)):=by
  exact uek η abF 4
 have g:((linear η abF)).coeff 32=η ((Gg abF 5)):=by
  exact uek η abF 5
 have b:((linear η abF)).coeff 64=η ((Gg abF 6)):=by
  exact uek η abF 6
 have k:((linear η abh)).coeff 4=η ((Gg abh 2)):=by
  exact uek η abh 2
 have l:((linear η abh)).coeff 8=η ((Gg abh 3)):=by
  exact uek η abh 3
 have d:((linear η abh)).coeff 16=η ((Gg abh 4)):=by
  exact uek η abh 4
 have e:((linear η abh)).coeff 32=η ((Gg abh 5)):=by
  exact uek η abh 5
 have a:((linear η abh)).coeff 64=η ((Gg abh 6)):=by
  exact uek η abh 6
 have o:((linear η Cz)^2).coeff 4=η ((Gg Cz 1)^2):=by
  have q:=QB (linear η Cz) (2^1) 1
  rw[uek,<-map_pow] at q
  exact q
 have p:((linear η Cz)^2).coeff 8=η ((Gg Cz 2)^2):=by
  have q:=QB (linear η Cz) (2^2) 1
  rw[uek,<-map_pow] at q
  exact q
 have h:((linear η Cz)^2).coeff 16=η ((Gg Cz 3)^2):=by
  have q:=QB (linear η Cz) (2^3) 1
  rw[uek,<-map_pow] at q
  exact q
 have j:((linear η Cz)^2).coeff 32=η ((Gg Cz 4)^2):=by
  have q:=QB (linear η Cz) (2^4) 1
  rw[uek,<-map_pow] at q
  exact q
 have c:((linear η Cz)^2).coeff 64=η ((Gg Cz 5)^2):=by
  have q:=QB (linear η Cz) (2^5) 1
  rw[uek,<-map_pow] at q
  exact q
 refine⟨?_,?_,?_,?_,?_⟩
 ·rw[diT (ueW η abF) (ueW η abh) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[f,g,b,d,e,a,h,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[diS (ueW η abF) (ueW η abh) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[n,g,b,l,e,a,p,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[cVF (ueW η abF) (ueW η abh) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[n,f,b,l,d,a,p,h,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[diR (ueW η abF) (ueW η abh) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[m,g,b,k,e,a,o,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[cVE (ueW η abF) (ueW η abh) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[m,f,b,k,d,a,o,h,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
lemma jU9(η:BF64 →+* F):
 ((linear η abF)*(linear η Cz)*(linear η Cz)^2).coeff 112=η (iU 659853487343556307) /\
 ((linear η abF)*(linear η Cz)*(linear η Cz)^2).coeff 104=η (iU 12268719832636386239) /\
 ((linear η abF)*(linear η Cz)*(linear η Cz)^2).coeff 88=η (iU 7540430999259856312) /\
 ((linear η abF)*(linear η Cz)*(linear η Cz)^2).coeff 100=η (iU 16091260822429777432) /\
 ((linear η abF)*(linear η Cz)*(linear η Cz)^2).coeff 84=η (iU 17028981701210342382):=by
 have k:((linear η abF)).coeff 4=η ((Gg abF 2)):=by
  exact uek η abF 2
 have l:((linear η abF)).coeff 8=η ((Gg abF 3)):=by
  exact uek η abF 3
 have d:((linear η abF)).coeff 16=η ((Gg abF 4)):=by
  exact uek η abF 4
 have e:((linear η abF)).coeff 32=η ((Gg abF 5)):=by
  exact uek η abF 5
 have a:((linear η abF)).coeff 64=η ((Gg abF 6)):=by
  exact uek η abF 6
 have m:((linear η Cz)).coeff 4=η ((Gg Cz 2)):=by
  exact uek η Cz 2
 have o:((linear η Cz)).coeff 8=η ((Gg Cz 3)):=by
  exact uek η Cz 3
 have f:((linear η Cz)).coeff 16=η ((Gg Cz 4)):=by
  exact uek η Cz 4
 have h:((linear η Cz)).coeff 32=η ((Gg Cz 5)):=by
  exact uek η Cz 5
 have b:((linear η Cz)).coeff 64=η ((Gg Cz 6)):=by
  exact uek η Cz 6
 have n:((linear η Cz)^2).coeff 4=η ((Gg Cz 1)^2):=by
  have q:=QB (linear η Cz) (2^1) 1
  rw[uek,<-map_pow] at q
  exact q
 have p:((linear η Cz)^2).coeff 8=η ((Gg Cz 2)^2):=by
  have q:=QB (linear η Cz) (2^2) 1
  rw[uek,<-map_pow] at q
  exact q
 have g:((linear η Cz)^2).coeff 16=η ((Gg Cz 3)^2):=by
  have q:=QB (linear η Cz) (2^3) 1
  rw[uek,<-map_pow] at q
  exact q
 have j:((linear η Cz)^2).coeff 32=η ((Gg Cz 4)^2):=by
  have q:=QB (linear η Cz) (2^4) 1
  rw[uek,<-map_pow] at q
  exact q
 have c:((linear η Cz)^2).coeff 64=η ((Gg Cz 5)^2):=by
  have q:=QB (linear η Cz) (2^5) 1
  rw[uek,<-map_pow] at q
  exact q
 refine⟨?_,?_,?_,?_,?_⟩
 ·rw[diT (ueW η abF) (ueW η Cz) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[d,e,a,f,h,b,g,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[diS (ueW η abF) (ueW η Cz) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[l,e,a,o,h,b,p,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[cVF (ueW η abF) (ueW η Cz) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[l,d,a,o,f,b,p,g,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[diR (ueW η abF) (ueW η Cz) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[k,e,a,m,h,b,n,j,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
 ·rw[cVE (ueW η abF) (ueW η Cz) (show aa5 ((linear η Cz)^2) from (ueW η Cz).ad4 1)]
  simp only[k,d,a,m,f,b,n,g,c,<-map_mul,<-map_add]
  exact congrArg η (by simp only[<- Ts.aqJ,Ts.aAU,Ts.aM7,Ts.aM6];decide+kernel)
lemma mmu(η:BF64 →+* F)(x y z u v:F)
 (h0:x*η (iU 12920366921436690840)+y*η (iU 1420109269641760990)+z*η (iU 515413194736627773)+u*η (iU 4763782818202653922)+v*η (iU 659853487343556307)=0)
 (h1:x*η (iU 15065229610042406734)+y*η (iU 12005945367384949897)+z*η (iU 14831537734566429823)+u*η (iU 17995450015709424488)+v*η (iU 12268719832636386239)=0)
 (h2:x*η (iU 18390192833814450996)+y*η (iU 1981125913006896719)+z*η (iU 8723272026410266924)+u*η (iU 9019956970791471461)+v*η (iU 7540430999259856312)=0)
 (h3:x*η (iU 6158588192623893190)+y*η (iU 7881385029005910825)+z*η (iU 13624262735580370923)+u*η (iU 16964235535127383849)+v*η (iU 16091260822429777432)=0)
 (h4:x*η (iU 11145544052601001971)+y*η (iU 17454737284002287384)+z*η (iU 2818869037069284184)+u*η (iU 16416434377726970570)+v*η (iU 17028981701210342382)=0)
 :x=0/\y=0/\z=0/\u=0/\v=0:=by
 refine⟨?_,?_,?_,?_,?_⟩
 ·have a:iU 1554965133710735943*iU 12920366921436690840+iU 8458861944540081488*iU 15065229610042406734+iU 5881402136204488136*iU 18390192833814450996+iU 17571410316902375841*iU 6158588192623893190+iU 6945848019918712185*iU 11145544052601001971=1:=by decide+kernel
  have b:iU 1554965133710735943*iU 1420109269641760990+iU 8458861944540081488*iU 12005945367384949897+iU 5881402136204488136*iU 1981125913006896719+iU 17571410316902375841*iU 7881385029005910825+iU 6945848019918712185*iU 17454737284002287384=0:=by decide+kernel
  have c:iU 1554965133710735943*iU 515413194736627773+iU 8458861944540081488*iU 14831537734566429823+iU 5881402136204488136*iU 8723272026410266924+iU 17571410316902375841*iU 13624262735580370923+iU 6945848019918712185*iU 2818869037069284184=0:=by decide+kernel
  have d:iU 1554965133710735943*iU 4763782818202653922+iU 8458861944540081488*iU 17995450015709424488+iU 5881402136204488136*iU 9019956970791471461+iU 17571410316902375841*iU 16964235535127383849+iU 6945848019918712185*iU 16416434377726970570=0:=by decide+kernel
  have e:iU 1554965133710735943*iU 659853487343556307+iU 8458861944540081488*iU 12268719832636386239+iU 5881402136204488136*iU 7540430999259856312+iU 17571410316902375841*iU 16091260822429777432+iU 6945848019918712185*iU 17028981701210342382=0:=by decide+kernel
  have g:x*(η (iU 1554965133710735943)*η (iU 12920366921436690840)+η (iU 8458861944540081488)*η (iU 15065229610042406734)+η (iU 5881402136204488136)*η (iU 18390192833814450996)+η (iU 17571410316902375841)*η (iU 6158588192623893190)+η (iU 6945848019918712185)*η (iU 11145544052601001971))+y*(η (iU 1554965133710735943)*η (iU 1420109269641760990)+η (iU 8458861944540081488)*η (iU 12005945367384949897)+η (iU 5881402136204488136)*η (iU 1981125913006896719)+η (iU 17571410316902375841)*η (iU 7881385029005910825)+η (iU 6945848019918712185)*η (iU 17454737284002287384))+z*(η (iU 1554965133710735943)*η (iU 515413194736627773)+η (iU 8458861944540081488)*η (iU 14831537734566429823)+η (iU 5881402136204488136)*η (iU 8723272026410266924)+η (iU 17571410316902375841)*η (iU 13624262735580370923)+η (iU 6945848019918712185)*η (iU 2818869037069284184))+u*(η (iU 1554965133710735943)*η (iU 4763782818202653922)+η (iU 8458861944540081488)*η (iU 17995450015709424488)+η (iU 5881402136204488136)*η (iU 9019956970791471461)+η (iU 17571410316902375841)*η (iU 16964235535127383849)+η (iU 6945848019918712185)*η (iU 16416434377726970570))+v*(η (iU 1554965133710735943)*η (iU 659853487343556307)+η (iU 8458861944540081488)*η (iU 12268719832636386239)+η (iU 5881402136204488136)*η (iU 7540430999259856312)+η (iU 17571410316902375841)*η (iU 16091260822429777432)+η (iU 6945848019918712185)*η (iU 17028981701210342382))=0:=by
   linear_combination η (iU 1554965133710735943)*h0+η (iU 8458861944540081488)*h1+η (iU 5881402136204488136)*h2+η (iU 17571410316902375841)*h3+η (iU 6945848019918712185)*h4
  simpa only[<-map_mul,<-map_add,a,b,c,d,e,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have a:iU 3388295610465137521*iU 12920366921436690840+iU 17059476024075683935*iU 15065229610042406734+iU 17379955914906134644*iU 18390192833814450996+iU 949509829992146780*iU 6158588192623893190+iU 16986973306688215796*iU 11145544052601001971=0:=by decide+kernel
  have b:iU 3388295610465137521*iU 1420109269641760990+iU 17059476024075683935*iU 12005945367384949897+iU 17379955914906134644*iU 1981125913006896719+iU 949509829992146780*iU 7881385029005910825+iU 16986973306688215796*iU 17454737284002287384=1:=by decide+kernel
  have c:iU 3388295610465137521*iU 515413194736627773+iU 17059476024075683935*iU 14831537734566429823+iU 17379955914906134644*iU 8723272026410266924+iU 949509829992146780*iU 13624262735580370923+iU 16986973306688215796*iU 2818869037069284184=0:=by decide+kernel
  have d:iU 3388295610465137521*iU 4763782818202653922+iU 17059476024075683935*iU 17995450015709424488+iU 17379955914906134644*iU 9019956970791471461+iU 949509829992146780*iU 16964235535127383849+iU 16986973306688215796*iU 16416434377726970570=0:=by decide+kernel
  have e:iU 3388295610465137521*iU 659853487343556307+iU 17059476024075683935*iU 12268719832636386239+iU 17379955914906134644*iU 7540430999259856312+iU 949509829992146780*iU 16091260822429777432+iU 16986973306688215796*iU 17028981701210342382=0:=by decide+kernel
  have g:x*(η (iU 3388295610465137521)*η (iU 12920366921436690840)+η (iU 17059476024075683935)*η (iU 15065229610042406734)+η (iU 17379955914906134644)*η (iU 18390192833814450996)+η (iU 949509829992146780)*η (iU 6158588192623893190)+η (iU 16986973306688215796)*η (iU 11145544052601001971))+y*(η (iU 3388295610465137521)*η (iU 1420109269641760990)+η (iU 17059476024075683935)*η (iU 12005945367384949897)+η (iU 17379955914906134644)*η (iU 1981125913006896719)+η (iU 949509829992146780)*η (iU 7881385029005910825)+η (iU 16986973306688215796)*η (iU 17454737284002287384))+z*(η (iU 3388295610465137521)*η (iU 515413194736627773)+η (iU 17059476024075683935)*η (iU 14831537734566429823)+η (iU 17379955914906134644)*η (iU 8723272026410266924)+η (iU 949509829992146780)*η (iU 13624262735580370923)+η (iU 16986973306688215796)*η (iU 2818869037069284184))+u*(η (iU 3388295610465137521)*η (iU 4763782818202653922)+η (iU 17059476024075683935)*η (iU 17995450015709424488)+η (iU 17379955914906134644)*η (iU 9019956970791471461)+η (iU 949509829992146780)*η (iU 16964235535127383849)+η (iU 16986973306688215796)*η (iU 16416434377726970570))+v*(η (iU 3388295610465137521)*η (iU 659853487343556307)+η (iU 17059476024075683935)*η (iU 12268719832636386239)+η (iU 17379955914906134644)*η (iU 7540430999259856312)+η (iU 949509829992146780)*η (iU 16091260822429777432)+η (iU 16986973306688215796)*η (iU 17028981701210342382))=0:=by
   linear_combination η (iU 3388295610465137521)*h0+η (iU 17059476024075683935)*h1+η (iU 17379955914906134644)*h2+η (iU 949509829992146780)*h3+η (iU 16986973306688215796)*h4
  simpa only[<-map_mul,<-map_add,a,b,c,d,e,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have a:iU 1849573894586277786*iU 12920366921436690840+iU 5761288494007852954*iU 15065229610042406734+iU 9221783232800191215*iU 18390192833814450996+iU 17921086284476473373*iU 6158588192623893190+iU 3309787793070417890*iU 11145544052601001971=0:=by decide+kernel
  have b:iU 1849573894586277786*iU 1420109269641760990+iU 5761288494007852954*iU 12005945367384949897+iU 9221783232800191215*iU 1981125913006896719+iU 17921086284476473373*iU 7881385029005910825+iU 3309787793070417890*iU 17454737284002287384=0:=by decide+kernel
  have c:iU 1849573894586277786*iU 515413194736627773+iU 5761288494007852954*iU 14831537734566429823+iU 9221783232800191215*iU 8723272026410266924+iU 17921086284476473373*iU 13624262735580370923+iU 3309787793070417890*iU 2818869037069284184=1:=by decide+kernel
  have d:iU 1849573894586277786*iU 4763782818202653922+iU 5761288494007852954*iU 17995450015709424488+iU 9221783232800191215*iU 9019956970791471461+iU 17921086284476473373*iU 16964235535127383849+iU 3309787793070417890*iU 16416434377726970570=0:=by decide+kernel
  have e:iU 1849573894586277786*iU 659853487343556307+iU 5761288494007852954*iU 12268719832636386239+iU 9221783232800191215*iU 7540430999259856312+iU 17921086284476473373*iU 16091260822429777432+iU 3309787793070417890*iU 17028981701210342382=0:=by decide+kernel
  have g:x*(η (iU 1849573894586277786)*η (iU 12920366921436690840)+η (iU 5761288494007852954)*η (iU 15065229610042406734)+η (iU 9221783232800191215)*η (iU 18390192833814450996)+η (iU 17921086284476473373)*η (iU 6158588192623893190)+η (iU 3309787793070417890)*η (iU 11145544052601001971))+y*(η (iU 1849573894586277786)*η (iU 1420109269641760990)+η (iU 5761288494007852954)*η (iU 12005945367384949897)+η (iU 9221783232800191215)*η (iU 1981125913006896719)+η (iU 17921086284476473373)*η (iU 7881385029005910825)+η (iU 3309787793070417890)*η (iU 17454737284002287384))+z*(η (iU 1849573894586277786)*η (iU 515413194736627773)+η (iU 5761288494007852954)*η (iU 14831537734566429823)+η (iU 9221783232800191215)*η (iU 8723272026410266924)+η (iU 17921086284476473373)*η (iU 13624262735580370923)+η (iU 3309787793070417890)*η (iU 2818869037069284184))+u*(η (iU 1849573894586277786)*η (iU 4763782818202653922)+η (iU 5761288494007852954)*η (iU 17995450015709424488)+η (iU 9221783232800191215)*η (iU 9019956970791471461)+η (iU 17921086284476473373)*η (iU 16964235535127383849)+η (iU 3309787793070417890)*η (iU 16416434377726970570))+v*(η (iU 1849573894586277786)*η (iU 659853487343556307)+η (iU 5761288494007852954)*η (iU 12268719832636386239)+η (iU 9221783232800191215)*η (iU 7540430999259856312)+η (iU 17921086284476473373)*η (iU 16091260822429777432)+η (iU 3309787793070417890)*η (iU 17028981701210342382))=0:=by
   linear_combination η (iU 1849573894586277786)*h0+η (iU 5761288494007852954)*h1+η (iU 9221783232800191215)*h2+η (iU 17921086284476473373)*h3+η (iU 3309787793070417890)*h4
  simpa only[<-map_mul,<-map_add,a,b,c,d,e,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have a:iU 4625109544540561307*iU 12920366921436690840+iU 6164222054377514808*iU 15065229610042406734+iU 11036355617437878157*iU 18390192833814450996+iU 7950593869985730685*iU 6158588192623893190+iU 17085007435096102255*iU 11145544052601001971=0:=by decide+kernel
  have b:iU 4625109544540561307*iU 1420109269641760990+iU 6164222054377514808*iU 12005945367384949897+iU 11036355617437878157*iU 1981125913006896719+iU 7950593869985730685*iU 7881385029005910825+iU 17085007435096102255*iU 17454737284002287384=0:=by decide+kernel
  have c:iU 4625109544540561307*iU 515413194736627773+iU 6164222054377514808*iU 14831537734566429823+iU 11036355617437878157*iU 8723272026410266924+iU 7950593869985730685*iU 13624262735580370923+iU 17085007435096102255*iU 2818869037069284184=0:=by decide+kernel
  have d:iU 4625109544540561307*iU 4763782818202653922+iU 6164222054377514808*iU 17995450015709424488+iU 11036355617437878157*iU 9019956970791471461+iU 7950593869985730685*iU 16964235535127383849+iU 17085007435096102255*iU 16416434377726970570=1:=by decide+kernel
  have e:iU 4625109544540561307*iU 659853487343556307+iU 6164222054377514808*iU 12268719832636386239+iU 11036355617437878157*iU 7540430999259856312+iU 7950593869985730685*iU 16091260822429777432+iU 17085007435096102255*iU 17028981701210342382=0:=by decide+kernel
  have g:x*(η (iU 4625109544540561307)*η (iU 12920366921436690840)+η (iU 6164222054377514808)*η (iU 15065229610042406734)+η (iU 11036355617437878157)*η (iU 18390192833814450996)+η (iU 7950593869985730685)*η (iU 6158588192623893190)+η (iU 17085007435096102255)*η (iU 11145544052601001971))+y*(η (iU 4625109544540561307)*η (iU 1420109269641760990)+η (iU 6164222054377514808)*η (iU 12005945367384949897)+η (iU 11036355617437878157)*η (iU 1981125913006896719)+η (iU 7950593869985730685)*η (iU 7881385029005910825)+η (iU 17085007435096102255)*η (iU 17454737284002287384))+z*(η (iU 4625109544540561307)*η (iU 515413194736627773)+η (iU 6164222054377514808)*η (iU 14831537734566429823)+η (iU 11036355617437878157)*η (iU 8723272026410266924)+η (iU 7950593869985730685)*η (iU 13624262735580370923)+η (iU 17085007435096102255)*η (iU 2818869037069284184))+u*(η (iU 4625109544540561307)*η (iU 4763782818202653922)+η (iU 6164222054377514808)*η (iU 17995450015709424488)+η (iU 11036355617437878157)*η (iU 9019956970791471461)+η (iU 7950593869985730685)*η (iU 16964235535127383849)+η (iU 17085007435096102255)*η (iU 16416434377726970570))+v*(η (iU 4625109544540561307)*η (iU 659853487343556307)+η (iU 6164222054377514808)*η (iU 12268719832636386239)+η (iU 11036355617437878157)*η (iU 7540430999259856312)+η (iU 7950593869985730685)*η (iU 16091260822429777432)+η (iU 17085007435096102255)*η (iU 17028981701210342382))=0:=by
   linear_combination η (iU 4625109544540561307)*h0+η (iU 6164222054377514808)*h1+η (iU 11036355617437878157)*h2+η (iU 7950593869985730685)*h3+η (iU 17085007435096102255)*h4
  simpa only[<-map_mul,<-map_add,a,b,c,d,e,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 ·have a:iU 16304860095463546133*iU 12920366921436690840+iU 8347829123372175612*iU 15065229610042406734+iU 5257671627417223303*iU 18390192833814450996+iU 16259354835231556107*iU 6158588192623893190+iU 4352429020051104724*iU 11145544052601001971=0:=by decide+kernel
  have b:iU 16304860095463546133*iU 1420109269641760990+iU 8347829123372175612*iU 12005945367384949897+iU 5257671627417223303*iU 1981125913006896719+iU 16259354835231556107*iU 7881385029005910825+iU 4352429020051104724*iU 17454737284002287384=0:=by decide+kernel
  have c:iU 16304860095463546133*iU 515413194736627773+iU 8347829123372175612*iU 14831537734566429823+iU 5257671627417223303*iU 8723272026410266924+iU 16259354835231556107*iU 13624262735580370923+iU 4352429020051104724*iU 2818869037069284184=0:=by decide+kernel
  have d:iU 16304860095463546133*iU 4763782818202653922+iU 8347829123372175612*iU 17995450015709424488+iU 5257671627417223303*iU 9019956970791471461+iU 16259354835231556107*iU 16964235535127383849+iU 4352429020051104724*iU 16416434377726970570=0:=by decide+kernel
  have e:iU 16304860095463546133*iU 659853487343556307+iU 8347829123372175612*iU 12268719832636386239+iU 5257671627417223303*iU 7540430999259856312+iU 16259354835231556107*iU 16091260822429777432+iU 4352429020051104724*iU 17028981701210342382=1:=by decide+kernel
  have g:x*(η (iU 16304860095463546133)*η (iU 12920366921436690840)+η (iU 8347829123372175612)*η (iU 15065229610042406734)+η (iU 5257671627417223303)*η (iU 18390192833814450996)+η (iU 16259354835231556107)*η (iU 6158588192623893190)+η (iU 4352429020051104724)*η (iU 11145544052601001971))+y*(η (iU 16304860095463546133)*η (iU 1420109269641760990)+η (iU 8347829123372175612)*η (iU 12005945367384949897)+η (iU 5257671627417223303)*η (iU 1981125913006896719)+η (iU 16259354835231556107)*η (iU 7881385029005910825)+η (iU 4352429020051104724)*η (iU 17454737284002287384))+z*(η (iU 16304860095463546133)*η (iU 515413194736627773)+η (iU 8347829123372175612)*η (iU 14831537734566429823)+η (iU 5257671627417223303)*η (iU 8723272026410266924)+η (iU 16259354835231556107)*η (iU 13624262735580370923)+η (iU 4352429020051104724)*η (iU 2818869037069284184))+u*(η (iU 16304860095463546133)*η (iU 4763782818202653922)+η (iU 8347829123372175612)*η (iU 17995450015709424488)+η (iU 5257671627417223303)*η (iU 9019956970791471461)+η (iU 16259354835231556107)*η (iU 16964235535127383849)+η (iU 4352429020051104724)*η (iU 16416434377726970570))+v*(η (iU 16304860095463546133)*η (iU 659853487343556307)+η (iU 8347829123372175612)*η (iU 12268719832636386239)+η (iU 5257671627417223303)*η (iU 7540430999259856312)+η (iU 16259354835231556107)*η (iU 16091260822429777432)+η (iU 4352429020051104724)*η (iU 17028981701210342382))=0:=by
   linear_combination η (iU 16304860095463546133)*h0+η (iU 8347829123372175612)*h1+η (iU 5257671627417223303)*h2+η (iU 16259354835231556107)*h3+η (iU 4352429020051104724)*h4
  simpa only[<-map_mul,<-map_add,a,b,c,d,e,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
end
end ProximityPrize.SubmissionBinaryLower.DE.J65
end UnitJRank65
section UnitJExpand65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.J65
open Polynomial Fq ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private def bh8(x:ℕ):Prop:=x<=4\/x=8\/x=16\/x=32\/x=64
private lemma dDM{p:F[X]}(b:aa5 p){n:ℕ}(h:p.coeff n≠0):
  ∃i j:ℕ,bh8 i/\(j=0\/i=0)/\n=128*j+i:=by
 by_cases c:n<128
 ·exact⟨n,0,by have:=bits b h c;unfold bh8;omega,Or.inl rfl,by omega⟩
 obtain⟨i,rfl⟩:=b n (by omega) h
 have a:7<=i:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp (le_of_not_gt c)
 obtain⟨j,hj⟩:=pow_dvd_pow (2:ℕ) a
 exact⟨0,j,Or.inl (by decide),Or.inr rfl,hj⟩
lemma ey5{a b:F[X]}{n:ℕ}(h:(a*b^128).coeff n≠0):
  ∃i j:ℕ,i<=a.natDegree/\n=128*j+i:=by
 obtain⟨i,k,e,hi,hk⟩:=factor h
 obtain⟨j,hj,_⟩:=uiL b 7 k hk
 norm_num at hj
 exact⟨i,j,le_natDegree_of_ne_zero hi,by omega⟩
private lemma jbr{p:F[X]}(a:aa5 p){k:ℕ}(b:(p).coeff k≠0):
  ∃p j:ℕ,bh8 p/\(j=0\/p=0)/\k=128*j+p:=by
 exact dDM a b
private lemma ga7{p q:F[X]}(a:aa5 p)(b:aa5 q){k:ℕ}(c:(p*q).coeff k≠0):
  ∃p q j:ℕ,bh8 p/\bh8 q/\(j=0\/p=0\/q=0)/\k=128*j+p+q:=by
 obtain⟨x,y,e,hx,hy⟩:=factor c
 obtain⟨p₀,j,p₁,z₁,ej⟩:=jbr a hx
 obtain⟨q₀,d,q₁,z₂,ed⟩:=dDM b hy
 exact⟨p₀,q₀,j+d,p₁,q₁,by omega,by omega⟩
private lemma jbs{p q r:F[X]}(a:aa5 p)(b:aa5 q)(c:aa5 r){k:ℕ}(f:(p*q*r).coeff k≠0):
  ∃p q r j:ℕ,bh8 p/\bh8 q/\bh8 r/\(j=0\/p=0\/q=0\/r=0)/\k=128*j+p+q+r:=by
 obtain⟨x,y,e,hx,hy⟩:=factor f
 obtain⟨p₀,q₀,j,p₁,q₁,z₁,ej⟩:=ga7 a b hx
 obtain⟨r₀,d,r₁,z₂,ed⟩:=dDM c hy
 exact⟨p₀,q₀,r₀,j+d,p₁,q₁,r₁,by omega,by omega⟩
def biB(i:ℕ):Prop:=i=112\/i=104\/i=88\/i=100\/i=84
lemma aD2{a p q:F[X]}(l:a.natDegree<=3)(f:aa5 p)(g:aa5 q)
  (b:F[X])(m n i:ℕ)(k:n<=3)(c:biB i):
 (a*b^128*(p*q)).coeff (n+128*m+i)=0:=by
 by_contra h
 obtain⟨x,y,eq,hx,hy⟩:=factor h
 obtain⟨u,j,hu,ex⟩:=ey5 hx
 obtain⟨v,w,d,hv,hw,_,ey⟩:=ga7 f g hy
 unfold bh8 at hv hw
 unfold biB at c
 have e:j+d=m:=by omega
 omega
lemma eKu{a p:F[X]}(h:a.natDegree<=4)(e:aa5 p)
  (b:F[X])(m n i:ℕ)(g:n<=3)(c:biB i):
 (a*b^128*p).coeff (n+128*m+i)=0:=by
 by_contra f
 obtain⟨x,y,eq,hx,hy⟩:=factor f
 obtain⟨u,j,hu,ex⟩:=ey5 hx
 obtain⟨v,d,hv,_,ey⟩:=dDM e hy
 unfold bh8 at hv
 unfold biB at c
 omega
private lemma hXS(x y z d u j n m i:ℕ)
 (c:bh8 x)(e:bh8 y)(f:bh8 z)(a:d=0\/x=0\/y=0\/z=0)
 (b:biB i)(q:u<=3)(l:n<=3)(r:128*j+u<=n+128*m)
 (o:128*j+u+(128*d+x+y+z)=n+128*m+i):
 128*j+u=n+128*m/\128*d+x+y+z=i:=by
 unfold bh8 at c e f
 unfold biB at b
 have s:x<=64:=by clear*-c;omega
 have t:y<=64:=by clear*-e;omega
 have v:z<=64:=by clear*-f;omega
 have g:j+d=m:=by omega
 have k:x+y+z=i:=by
  rcases b with rfl|rfl|rfl|rfl|rfl<;>omega
 have p:d=0:=by
  rcases a with h|h|h|h
  ·exact h
  all_goals rcases b with rfl|rfl|rfl|rfl|rfl<;>omega
 omega
lemma dhF{a p q r:F[X]}(o:a.natDegree<=3)(s:aa5 p)(t:aa5 q)(v:aa5 r)
  (b:F[X])(m n i:ℕ)(g:n<=3)(k:biB i)
  (w:(a*b^128).natDegree<=n+128*m):
  (a*b^128*(p*q*r)).coeff (n+128*m+i)=(a*b^128).coeff (n+128*m)*(p*q*r).coeff i:=by
 rw[coeff_mul,Finset.sum_eq_single (n+128*m,i)]
 ·rintro⟨x,y⟩ mem outside
  have l:x+y=n+128*m+i:=Finset.mem_antidiagonal.mp mem
  by_contra f
  have e:(a*b^128).coeff x≠0:=left_ne_zero_of_mul f
  obtain⟨u,j,hu,ex⟩:=ey5 e
  obtain⟨x0,y0,z0,d,vx,vy,vz,Tj,ey⟩:=jbs s t v (right_ne_zero_of_mul f:(p*q*r).coeff y≠0)
  have c:x<=n+128*m:=(le_natDegree_of_ne_zero e).trans w
  apply outside
  rw[Prod.mk.injEq,ex,ey]
  exact hXS _ _ _ _ _ _ _ _ _ vx vy vz Tj k (hu.trans o) g (ex ▸ c) (by rw[<-ex,<-ey];exact l)
 ·intro h;exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
end
end ProximityPrize.SubmissionBinaryLower.DE.J65
end EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.J65
open Polynomial Fq ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def bYV(a b c d f g h y l:F[X]):Prop:=
 (a*h+d)*(y*(a^128*l^2+b^128*l+c^128)+(d^128*l^2+f^128*l+g^128))^2+(b*h+f)*(y*(a^128*l^2+b^128*l+c^128)+(d^128*l^2+f^128*l+g^128))*(a^128*l^2+b^128*l+c^128)+(c*h+g)*(a^128*l^2+b^128*l+c^128)^2=0
variable {a b c d f g h y l:F[X]}
lemma lPX(e:bYV a b c d f g h y l):
  (a*(a^2)^128)*(h*y^2*l^4)+
  (a*(b^2)^128)*(h*y^2*l^2)+
  (b*(a^2)^128)*(h*y*l^4)+
  (b*(b^2)^128)*(h*y*l^2)+
  (b*(a*f+b*d)^128)*(h*l*l^2)+
  (a*(c^2)^128)*(h*y^2)+
  (d*(a^2)^128)*(y^2*l^4)+
  (d*(b^2)^128)*(y^2*l^2)+
  (d*(c^2)^128)*(y^2*1)+
  (b*(c^2)^128)*(h*y)+
  (f*(a^2)^128)*(y*l^4)+
  (f*(b^2)^128)*(y*l^2)+
  (f*(c^2)^128)*(y*1)+
  (c*(a^2)^128)*(h*l^4)+
  (c*(b^2)^128)*(h*l^2)+
  (c*(c^2)^128)*(h*1)+
  (g*(a^2)^128)*(l^4)+
  (g*(b^2)^128)*(l^2)+
  (g*(c^2)^128)*(1)+
  (a*(d^2)^128)*(h*l^4)+
  (a*(f^2)^128)*(h*l^2)+
  (a*(g^2)^128)*(h*1)+
  (d*(d^2)^128)*(l^4*1)+
  (d*(f^2)^128)*(l^2*1)+
  (d*(g^2)^128)*(1*1)+
  (b*(a*d)^128)*(h*l^4)+
  (b*(a*g)^128)*(h*l^2)+
  (b*(b*f)^128)*(h*l^2)+
  (b*(b*g)^128)*(h*l)+
  (b*(c*d)^128)*(h*l^2)+
  (b*(c*f)^128)*(h*l)+
  (b*(c*g)^128)*(h*1)+
  (f*(a*d)^128)*(l^4*1)+
  (f*(a*g)^128)*(l^2*1)+
  (f*(b*f)^128)*(l^2*1)+
  (f*(b*g)^128)*(l*1)+
  (f*(c*d)^128)*(l^2*1)+
  (f*(c*f)^128)*(l*1)+
  (f*(c*g)^128)*(1*1)+
  (f*(a*f+b*d)^128)*(l*l^2)=0:=by
 unfold bYV at e
 rw[CharTwo.add_sq,mul_pow,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq] at e
 have z:(a*f+b*d)^128=(a*f)^128+(b*d)^128:=add_pow_char_pow _ _ 2 7
 rw[z]
 linear_combination (norm:=(ring_nf;simp[CharTwo.two_eq_zero])) e
lemma jbB
 (v:a.natDegree<=3)
 (q:b.natDegree<=3)
 (z:c.natDegree<=3)
 (w:d.natDegree<=3)
 (r:f.natDegree<=3)
 (A:g.natDegree<=4)(sh:aa5 h)(t:aa5 y)(s:aa5 l)
 (C:bYV a b c d f g h y l)
 (m n i:ℕ)(e:n<=3)(j:biB i)
 (D:(a*(a^2)^128).natDegree<=n+128*m)
 (E:(a*(b^2)^128).natDegree<=n+128*m)
 (G:(b*(a^2)^128).natDegree<=n+128*m)
 (H:(b*(b^2)^128).natDegree<=n+128*m)
 (I:(b*(a*f+b*d)^128).natDegree<=n+128*m)
 :(a*(a^2)^128).coeff (n+128*m)*(h*y^2*l^4).coeff i+
   (a*(b^2)^128).coeff (n+128*m)*(h*y^2*l^2).coeff i+
   (b*(a^2)^128).coeff (n+128*m)*(h*y*l^4).coeff i+
   (b*(b^2)^128).coeff (n+128*m)*(h*y*l^2).coeff i+
   (b*(a*f+b*d)^128).coeff (n+128*m)*(h*l*l^2).coeff i=0:=by
 have k:aa5 (1:F[X]):=u1C (by simp)
 have x:aa5 (y^2):=t.ad4 1
 have p:aa5 (l^2):=s.ad4 1
 have o:aa5 (l^4):=s.ad4 2
 have B:=congrArg (fun u:F[X]=>u.coeff (n+128*m+i)) (lPX C)
 simp only[coeff_add,
  coeff_zero,
  dhF v sh x o (a^2) m n i e j D,
  dhF v sh x p (b^2) m n i e j E,
  dhF q sh t o (a^2) m n i e j G,
  dhF q sh t p (b^2) m n i e j H,
  dhF q sh s p (a*f+b*d) m n i e j I,
  aD2 v sh x (c^2) m n i e j,
  aD2 w x o (a^2) m n i e j,
  aD2 w x p (b^2) m n i e j,
  aD2 w x k (c^2) m n i e j,
  aD2 q sh t (c^2) m n i e j,
  aD2 r t o (a^2) m n i e j,
  aD2 r t p (b^2) m n i e j,
  aD2 r t k (c^2) m n i e j,
  aD2 z sh o (a^2) m n i e j,
  aD2 z sh p (b^2) m n i e j,
  aD2 z sh k (c^2) m n i e j,
  eKu A o (a^2) m n i e j,
  eKu A p (b^2) m n i e j,
  eKu A k (c^2) m n i e j,
  aD2 v sh o (d^2) m n i e j,
  aD2 v sh p (f^2) m n i e j,
  aD2 v sh k (g^2) m n i e j,
  aD2 w o k (d^2) m n i e j,
  aD2 w p k (f^2) m n i e j,
  aD2 w k k (g^2) m n i e j,
  aD2 q sh o (a*d) m n i e j,
  aD2 q sh p (a*g) m n i e j,
  aD2 q sh p (b*f) m n i e j,
  aD2 q sh s (b*g) m n i e j,
  aD2 q sh p (c*d) m n i e j,
  aD2 q sh s (c*f) m n i e j,
  aD2 q sh k (c*g) m n i e j,
  aD2 r o k (a*d) m n i e j,
  aD2 r p k (a*g) m n i e j,
  aD2 r p k (b*f) m n i e j,
  aD2 r s k (b*g) m n i e j,
  aD2 r p k (c*d) m n i e j,
  aD2 r s k (c*f) m n i e j,
  aD2 r k k (c*g) m n i e j,
  aD2 r s p (a*f+b*d) m n i e j,add_zero] at B
 exact B
end
end ProximityPrize.SubmissionBinaryLower.DE.J65
end UnitJExpand65
section UnitJQuart65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.J65
open Polynomial Fq ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma shape{a:F[X]}(d:a.natDegree<=3)(b:F[X]):
  ∃ m n:ℕ,n<=3/\(a*b^128).natDegree=n+128*m:=by
 by_cases c:a*b^128=0
 ·exact⟨0,0,by decide,by simp[c]⟩
 obtain⟨ax,bx⟩:=mul_ne_zero_iff.mp c
 exact⟨b.natDegree,a.natDegree,d,by rw[natDegree_mul ax bx,natDegree_pow]⟩
lemma mka(η:BF64 →+* F){a b c d f g:F[X]}
 (l:a.natDegree<=3)(k:b.natDegree<=3)(v:c.natDegree<=3)
 (x:d.natDegree<=3)(y:f.natDegree<=3)(A:g.natDegree<=4)(C:a≠0\/b≠0)
 (u:bYV a b c d f g (linear η abF) (linear η abh) (linear η Cz)):False:=by
 let S:Finset F[X]:={a*(a^2)^128,a*(b^2)^128,b*(a^2)^128,b*(b^2)^128,b*(a*f+b*d)^128}
 have B:(S.erase 0).Nonempty:=by
  rcases C with z|z
  ·exact⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp[S]⟩⟩
  ·exact⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp[S]⟩⟩
 obtain⟨w,mem,top⟩:=Finset.exists_max_image (S.erase 0) natDegree B
 obtain⟨nz',inside⟩:=Finset.mem_erase.mp mem
 have e:∀ p∈S,p.natDegree<=w.natDegree:=by
  intro p h
  by_cases z:p=0
  ·simp[z]
  exact top p (Finset.mem_erase.mpr ⟨z,h⟩)
 simp only[S,Finset.mem_insert,Finset.mem_singleton] at inside
 obtain⟨m,n,cn,en⟩:∃m n:ℕ,n<=3/\w.natDegree=n+128*m:=by
  rcases inside with rfl|rfl|rfl|rfl|rfl
  ·exact shape l _
  ·exact shape l _
  ·exact shape k _
  ·exact shape k _
  ·exact shape k _
 rw[en] at e
 have j:=fun i (hi:biB i)=>jbB l k v x y A (ueW η abF)
  (ueW η abh) (ueW η Cz) u m n i cn hi
  (e _ (by simp[S])) (e _ (by simp[S])) (e _ (by simp[S])) (e _ (by simp[S])) (e _ (by simp[S]))
 obtain⟨p00,p01,p02,p03,p04⟩:=jU5 η
 obtain⟨kM,p11,p12,mI,kU⟩:=jU6 η
 obtain⟨GK,EW,KR,Hw,FD⟩:=jU7 η
 obtain⟨TI,So,p32,p33,p34⟩:=jU8 η
 obtain⟨p40,p41,p42,p43,p44⟩:=jU9 η
 have o:=j 112 (by unfold biB;decide)
 rw[p00,kM,GK,TI,p40] at o
 have q:=j 104 (by unfold biB;decide)
 rw[p01,p11,EW,So,p41] at q
 have r:=j 88 (by unfold biB;decide)
 rw[p02,p12,KR,p32,p42] at r
 have s:=j 100 (by unfold biB;decide)
 rw[p03,mI,Hw,p33,p43] at s
 have t:=j 84 (by unfold biB;decide)
 rw[p04,kU,FD,p34,p44] at t
 obtain⟨z0,z1,z2,z3,z4⟩:=mmu η _ _ _ _ _ o q r s t
 apply leadingCoeff_ne_zero.mpr nz'
 change w.coeff w.natDegree=0
 rw[en]
 rcases inside with rfl|rfl|rfl|rfl|rfl
 ·exact z0
 ·exact z1
 ·exact z2
 ·exact z3
 ·exact z4
end
end ProximityPrize.SubmissionBinaryLower.DE.J65
end EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.J65
open Polynomial Fq ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def VT(a b c x y:F[X]):F[X]:=a*x^2+b*x*y+c*y^2
private lemma ehY{x y a r:F[X]}(b:IsCoprime y x)
 (dy:1200<y.natDegree)(c:a.natDegree<=1200)(k:ℕ)(e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have g:y∣a:=(b.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra d
  exact(not_le.mpr dy) ((natDegree_le_of_dvd g d).trans c)
 have f:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact⟨z,(mul_eq_zero.mp e).resolve_right f⟩
private lemma hHh{a b c d f x y:F[X]}(e:IsCoprime y x)
 (dy:1200<y.natDegree)
 (g:a.natDegree<=1200)(db:b.natDegree<=1200)(h:c.natDegree<=1200)
 (j:d.natDegree<=1200)(l:f.natDegree<=1200)
 (k:a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4=0):
 a=0/\b=0/\c=0/\d=0/\f=0:=by
 obtain⟨za,z⟩:=ehY (r:=b*x^3+c*x^2*y+d*x*y^2+f*y^3) e dy g 4 (by linear_combination k)
 obtain⟨zb,z⟩:=ehY (r:=c*x^2+d*x*y+f*y^2) e dy db 3 (by linear_combination z)
 obtain⟨zc,z⟩:=ehY (r:=d*x+f*y) e dy h 2 (by linear_combination z)
 obtain⟨zd,zf⟩:=ehY (r:=f) e dy j 1 (by linear_combination z)
 exact⟨za,zb,zc,zd,zf⟩
lemma mGv{A B C₀ D E G a b c d f g x y:F[X]}(H:IsCoprime y x)
 (top:1200<max x.natDegree y.natDegree)
 (o:A.natDegree<=600)
 (p:B.natDegree<=600)
 (e:C₀.natDegree<=600)
 (q:D.natDegree<=600)
 (r:E.natDegree<=600)
 (s:G.natDegree<=600)
 (t:a.natDegree<=600)
 (db:b.natDegree<=600)
 (v:c.natDegree<=600)
 (w:d.natDegree<=600)
 (C:f.natDegree<=600)
 (dg:g.natDegree<=600)
 (I:VT A B C₀ x y*VT d f g x y=VT D E G x y*VT a b c x y)(l:F[X]):
 VT A B C₀ l 1*VT d f g l 1=VT D E G l 1*VT a b c l 1:=by
 unfold VT at *
 let h:=(A*d)-(D*a)
 have J:h.natDegree<=1200:=by
  unfold h
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact(natDegree_mul_le.trans (Nat.add_le_add o w))
  ·exact(natDegree_mul_le.trans (Nat.add_le_add q t))
 let j:=(A*f+B*d)-(D*b+E*a)
 have K:j.natDegree<=1200:=by
  unfold j
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add o C)) (natDegree_mul_le.trans (Nat.add_le_add p w))))
  ·exact((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add q db)) (natDegree_mul_le.trans (Nat.add_le_add r t))))
 let k:=(A*g+B*f+C₀*d)-(D*c+E*b+G*a)
 have L:k.natDegree<=1200:=by
  unfold k
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add o dg)) (natDegree_mul_le.trans (Nat.add_le_add p C)))) (natDegree_mul_le.trans (Nat.add_le_add e w))))
  ·exact((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add q v)) (natDegree_mul_le.trans (Nat.add_le_add r db)))) (natDegree_mul_le.trans (Nat.add_le_add s t))))
 let m:=(B*g+C₀*f)-(E*c+G*b)
 have M:m.natDegree<=1200:=by
  unfold m
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add p dg)) (natDegree_mul_le.trans (Nat.add_le_add e C))))
  ·exact((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add r v)) (natDegree_mul_le.trans (Nat.add_le_add s db))))
 let n:=(C₀*g)-(G*c)
 have N:n.natDegree<=1200:=by
  unfold n
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact(natDegree_mul_le.trans (Nat.add_le_add e dg))
  ·exact(natDegree_mul_le.trans (Nat.add_le_add s v))
 have z:h=0/\j=0/\k=0/\m=0/\n=0:=by
  rcases lt_max_iff.mp top with u|u
  ·obtain⟨z4,z3,z2,z1,z0⟩:=hHh H.symm u N M L K J (by
    unfold h j k m n
    linear_combination I)
   exact⟨z0,z1,z2,z3,z4⟩
  apply hHh H u J K L M N
  unfold h j k m n
  linear_combination I
 obtain⟨z0,z1,z2,z3,z4⟩:=z
 unfold h at z0
 unfold j at z1
 unfold k at z2
 unfold m at z3
 unfold n at z4
 linear_combination l^4*z0+l^3*z1+l^2*z2+l*z3+z4
