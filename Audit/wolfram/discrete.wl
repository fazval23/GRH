ClearAll["Global`*"];
q=18480; d=9239; p=22 q; phi=EulerPhi[q];
If[!PrimeQ[d]||Mod[d,q]!=q/2-1,Abort[]];
lambda[n_]:=If[Length[FactorInteger[n]]==1,Log[FactorInteger[n][[1,1]]] (1-JacobiSymbol[n,d]),0];
terms=Select[Table[{n,lambda[n]},{n,q+1,2p,q}],Last[#]!=0&];
nodes=Union[{1/2,2},Select[terms[[All,1]]/p,1/2<#<2&]];
h=(t-1/2)^3 (2-t)^3/Sqrt[p];
op=Expand[D[t^2 D[h,t],t]];
hint=Integrate[h,t];
osum=Sum[Expand[h/.t->idx/p],{idx,lo,hi}]/.{lo->p/2,hi->2 p};
oint=p ((hint/.t->2)-(hint/.t->1/2));
disc=phi Total[Map[If[1/2<First[#]/p<2, Last[#] (h/.t->First[#]/p),0]&,terms]]-osum;
pieces=Table[
rr=Total[Map[Last[#] (1/First[#]-1/(p t))&, Select[terms,First[#]<=p nodes[[j]]&]]]-Log[p t]/phi-1/17;
prim=Integrate[Expand[rr op],t];
p ((prim/.t->nodes[[j+1]])-(prim/.t->nodes[[j]])),
{j,1,Length[nodes]-1}];
delta=Together[Expand[disc-phi Total[pieces]-(oint-osum)]];
delta=Expand[delta /. Log[n_Integer?Positive] :> Total[Map[Last[#] Log[First[#]]&,FactorInteger[n]]]];
variation=2 (h/.t->5/4);
checks={delta,Abs[oint-osum]<=variation,oint!=osum};
If[checks=!={0,True,True},Abort[]];
ToString[{checks,N[disc,15],N[oint-osum,15],N[variation,15]},InputForm]
