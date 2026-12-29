ClearAll["Global`*"];
q=18480; d=9239; p=22 q; phi=EulerPhi[q];
If[!PrimeQ[d]||Mod[d,q]!=q/2-1,Abort[]];
lambda[n_]:=If[Length[FactorInteger[n]]==1,Log[FactorInteger[n][[1,1]]] (1-JacobiSymbol[n,d]),0];
terms=Select[Table[{n,lambda[n]},{n,q+1,2p,q}],Last[#]!=0&];
nodes=Union[{1/2,2},Select[terms[[All,1]]/p,1/2<#<2&]];
w[t_]:=(t-1/2)^3 (2-t)^3;
wave=(p t)^(-1/2) w[t] Exp[-I u Log[t]];
oper=D[t^2 D[wave,t],t];
test[freq_,offset_]:=Module[{h=wave/.u->freq,dd=oper/.u->freq,direct,parts,rr},
direct=Total[Map[If[1/2<First[#]/p<2, Last[#] (h/.t->First[#]/p),0]&, terms]]-
  p/phi NIntegrate[Evaluate[h],{t,1/2,2},WorkingPrecision->50,PrecisionGoal->34];
parts=Sum[
 rr=Total[Map[Last[#] (1/First[#]-1/(p t))&, Select[terms,First[#]<=p nodes[[j]]&]]]-Log[p t]/phi-offset;
 p NIntegrate[Evaluate[rr dd],{t,nodes[[j]],nodes[[j+1]]},WorkingPrecision->50,PrecisionGoal->34],
 {j,1,Length[nodes]-1}];
{freq,offset,N[direct,12],N[parts,12],N[Abs[direct-parts],5],Abs[direct-parts]<10^-25}];
checks={test[0,0],test[2/3,1/17],test[-1,-3/29]};
If[!And@@(Last/@checks),Abort[]];
ToString[{q,d,p,phi,terms,checks},InputForm]
