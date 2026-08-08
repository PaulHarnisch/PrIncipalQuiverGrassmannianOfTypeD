F:= Rationals;


q_Number := function(n)
    local f, i, q;
    q:= Indeterminate(F,1);
    f:=1;
    for i in [1..n-1] do
        f:= f+ q^i;
    od;
    return f;
end;



q_Factorial := function(n)
    local f, i, q;
    f:= q_Number(n);
    q:= Indeterminate(F,1);
    for i in [1..n-1] do
        f:= f* q_Number(i);
    od;
    return f;
end;


q_Binomial:= function(n,k)
    local f, i , q;
    q:= Indeterminate(F,1);
    if n < k or n < 0 or k < 0 then
        return 0;
    fi; 
    f:= q_Factorial(n)/(q_Factorial(k)*q_Factorial(n-k));
    return f;
end;

BetterBinomial:= function(n,k)
    local b;
    b:= Binomial(n,k);
    if b < 0 then
        b:= 0;
    fi;
    return b;
end;


ProdP:= function(g,n)
    local k, prod;
    prod:= BetterBinomial(1,g[1]);
    for k in [2..n-1] do
        prod:= prod* BetterBinomial(k-g[k-1],g[k]-g[k-1]);
    od;
    prod:= prod* BetterBinomial(n-1-g[n-2],g[n]-g[n-2]);
    return prod;
end;


ProdI:= function(f,n)
    local k, prod;
    prod:= BetterBinomial(1,f[n])* BetterBinomial(1,f[n-1])*BetterBinomial(1+f[n-1]+f[n],f[n-2]);
    for k in [1..n-3] do
        prod:= prod* BetterBinomial(1+f[k+1],f[k]);
    od;
    return prod;
end;


q_ProdP:= function(g,n)
    local k, prod, q;
    q:= Indeterminate(F,1);
    prod:= q_Binomial(1,g[1]);
    for k in [2..n-1] do
        prod:= prod* q_Binomial(k-g[k-1],g[k]-g[k-1]);
    od;
    prod:= prod* q_Binomial(n-1-g[n-2],g[n]-g[n-2]);
    return prod;
end;


q_ProdI:= function(f,n)
    local k, prod, list, q;
    q:= Indeterminate(F,1);
    list:= [1..n-3];
    prod:= q_Binomial(1,f[n])* q_Binomial(1,f[n-1])*q_Binomial(1+f[n-1]+f[n],f[n-2]);
    for k in list do
        prod:= prod* q_Binomial(1+f[k+1],f[k]);
    od;
    return prod;
end;


Eulerform:= function(g,n)
    local i, sum, e;
    e:= [1..n-1];
    Add(e, n-1);
    sum:= 0;
    for i in [1..n-3] do
        sum:= sum + g[i]*(2+g[i]-g[i+1]);
    od;
    sum:= sum + g[n-2]*(1+2*(n-1)-(n-2)+g[n-2]-g[n-1]-g[n]) + g[n-1]*(1+ g[n-1]-(n-1)) + g[n]*(1+ g[n]-(n-1));
    return sum;
end;


ComputeEulerCharacteristic := function(n)
    local sum, e, dimI, g, ranges, i, j;
    e:= [1..n-1];
    Add(e, n-1);
    dimI:=Reversed([3..n]);
    Add(dimI, 1);   Add(dimI, 1);
    i:= Int((n+1)/2);

    ranges:= List([1..i], j -> [0..j]);
    for j in [i+1..n] do
        Add(ranges, [(e[j]-dimI[j])..e[j]] );
    od;
    sum:= Sum(Cartesian(ranges), g-> ProdP(g,n)*ProdI(e-g,n));
    return sum;
end;


ComputePoincarePolynomial := function(n)
    local sum, e, dimI, g, ranges, i, j, q;
    q:= Indeterminate(F,1);
    e:= [1..n-1];
    Add(e, n-1);
    dimI:=Reversed([3..n]);
    Add(dimI, 1);   Add(dimI, 1);
    i:= Int((n+1)/2);
    
    ranges:= List([1..i], j -> [0..j]);
    for j in [i+1..n] do
        Add(ranges, [(e[j]-dimI[j])..e[j]] );
    od;
    sum:= Sum(Cartesian(ranges), g->q^Eulerform(g,n) * q_ProdP(g,n) * q_ProdI(e-g,n));
    return sum;
end;


IsLogConcave:= function(s)
local i, n;
n:= Length(s);
for i in [1..n-2] do 
    if s[i]*s[i+2]>s[i+1]^2 then
        return false;
    fi;
od;
return true;
end;
