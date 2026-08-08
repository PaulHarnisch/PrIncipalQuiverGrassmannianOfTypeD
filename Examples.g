p3:=ComputePoincarePolynomial(3);
p4:=ComputePoincarePolynomial(4);
p5:=ComputePoincarePolynomial(5);
p6:=ComputePoincarePolynomial(6);
p7:=ComputePoincarePolynomial(7);
p8:=ComputePoincarePolynomial(8);
p9:=ComputePoincarePolynomial(9);
p10:=ComputePoincarePolynomial(10);
P:=[p3,p4,p5,p6,p7,p8,p9,p10];

L3:=Flat(CoefficientsOfLaurentPolynomial(p3)); 
L4:=Flat(CoefficientsOfLaurentPolynomial(p4));
L5:=Flat(CoefficientsOfLaurentPolynomial(p5));
L6:=Flat(CoefficientsOfLaurentPolynomial(p6));
L7:=Flat(CoefficientsOfLaurentPolynomial(p7));
L8:=Flat(CoefficientsOfLaurentPolynomial(p8));
L9:=Flat(CoefficientsOfLaurentPolynomial(p9));
L10:=Flat(CoefficientsOfLaurentPolynomial(p10));
L:=[L3,L4,L5,L6,L7,L8,L9,L10];
for i in [1..8] do Remove(L[i], Length(L[i])); od;


for i in [1..8] do 
    Print("poincare polynomial for n=");
    Print(i+2);
    Print(": ");
    Print(L[i]);
    Print(",\n");
od;

Print("\n");

for i in [1..8] do 
    Print("Poincare polynomial for n=");
    Print(i+2);
    Print(" is log-concave: ");
    Print(IsLogConcave(L[i]));
    Print(",\n");
od;

Print("\n");

for i in [3..12] do 
    Print("Euler characteristic for n=");
    Print(i);
    Print(": ");
    Print(ComputeEulerCharacteristic(i));
    Print(",\n");
od;

 Print("\n\n");

t3:=GenerateTuples(3); t3:=DeleteTuples3(t3);
t4:=GenerateTuples(4); t4:=DeleteTuples4(t4);
t5:=GenerateTuples(5); t5:=DeleteTuples5(t5);
t6:=GenerateTuples(6); t6:=DeleteTuples6(t6);
t:=[t3,t4,t5];

d3:=A3dimensions(FA3,t3);
d4:=D4dimensions(FD4,t4);
d5:=D5dimensions(FD5,t5);
d6:=D6dimensions(FD6,t6);
d:=[d3,d4,d5,d6];


for i in [1..3] do
    Print("For n=");Print(i+2);
    Print(" we assign every tuple the dimension of its corresponding cell");
    Print("\n");
    for j in [1..Length(t[i])] do
        Print(t[i][j]);Print(" - "); Print(d[i][j]); Print(", ");Print("\n");
    od;
    Print("\n\n");
od;
