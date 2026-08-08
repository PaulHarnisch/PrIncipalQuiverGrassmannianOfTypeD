LoadPackage("qpa");

A3:=Quiver(3, [[1,2,"a"], [1,3,"b"]]);
D4:=Quiver(4, [[1,2,"a"],[2,3,"b"],[2,4,"c"]]);
D5:=Quiver(5, [[1,2,"a"],[2,3,"b"],[3,4,"c"],[3,5,"d"]]);
D6:=Quiver(6, [[1,2,"a"],[2,3,"b"],[3,4,"c"],[4,5,"d"], [4,6,"e"]]);

F:= Rationals; 
FA3:=PathAlgebra(F,A3);
FD4:=PathAlgebra(F,D4);
FD5:=PathAlgebra(F,D5);
FD6:=PathAlgebra(F,D6);


#COMBINATORICS:

GenerateTuples := function(n)
    local U_big, U_small, subsets_big, subsets_small, i, tuples, cartesian_input, choice;
    U_big := [1..n+1]; 
    U_small := [1..n]; 
    subsets_big := []; 
    if n >= 3 then 
        for i in [1..n-2] do
            Add(subsets_big, Combinations(U_big, i)); 
        od; 
    fi; 
    subsets_small := Combinations(U_small, n-1); 
    cartesian_input := []; 
    for i in [1..Length(subsets_big)] do
        Add(cartesian_input, subsets_big[i]); 
    od; 
    Add(cartesian_input, subsets_small); 
    Add(cartesian_input, subsets_small); 
    tuples := []; 
    for choice in Cartesian(cartesian_input) do
        Add(tuples, List(choice, Set)); 
    od; 
    return tuples; 
end;



DeleteTuples3 := function(tuples)
    local nmbr_admissible_tuples, i;

    nmbr_admissible_tuples := [];

    for i in [1..36] do
        if IsSubset(tuples[i][2], Intersection(tuples[i][1], [1,3])) then
            if IsSubset(tuples[i][3], Intersection(tuples[i][1], [1,2])) then
                Add(nmbr_admissible_tuples, tuples[i]);
            fi;
        fi;
    od;

    return nmbr_admissible_tuples;
end;




DeleteTuples4 := function(tuples)
    local nmbr_admissible_tuples, i;

    nmbr_admissible_tuples := [];

    for i in [1..800] do
        if IsSubset(tuples[i][2], Intersection(tuples[i][1], [1,3,4,5])) then
            if IsSubset(tuples[i][3], Intersection(tuples[i][2], [1,2,4])) then
                if IsSubset(tuples[i][4], Intersection(tuples[i][2], [1,2,3])) then
                    Add(nmbr_admissible_tuples, tuples[i] );
                fi;
            fi;
        fi;
    od;

    return nmbr_admissible_tuples;
end;



DeleteTuples5 := function(tuples)
    local admissible_tuples, i;

    admissible_tuples := [];

    for i in [1..Length(tuples)] do
        if IsSubset(tuples[i][2], Intersection(tuples[i][1], [1,3,4,5,6])) then
            if IsSubset(tuples[i][3], Intersection(tuples[i][2], [1,2,4,5,6])) then
                if IsSubset(tuples[i][4], Intersection(tuples[i][3], [1,2,3,5])) then
                    if IsSubset(tuples[i][5], Intersection(tuples[i][3], [1,2,3,4])) then
                        Add(admissible_tuples, tuples[i] );
                    fi;
                fi;
            fi;
        fi;
    od;

    return admissible_tuples;
end;


DeleteTuples6 := function(tuples)
    local admissible_tuples, i;

    admissible_tuples := [];

    for i in [1..Length(tuples)] do
        if IsSubset(tuples[i][2], Intersection(tuples[i][1], [1,3,4,5,6,7])) then
            if IsSubset(tuples[i][3], Intersection(tuples[i][2], [1,2,4,5,6,7])) then
                if IsSubset(tuples[i][4], Intersection(tuples[i][3], [1,2,3,5,6,7])) then
                    if IsSubset(tuples[i][5], Intersection(tuples[i][4], [1,2,3,4,6])) then
                        if IsSubset(tuples[i][6], Intersection(tuples[i][4], [1,2,3,4,5])) then
                            Add(admissible_tuples, tuples[i] );
                        fi;
                    fi;
                fi;
            fi;
        fi;
    od;

    return admissible_tuples;
end;



#REPRESENTATION THEORY:


AssignDegree:= function(A)
    local indecP, indecI, n, deg, indec, i;
    indecP:= IndecProjectiveModules(A);
    indecI:= IndecInjectiveModules(A);
    n:= Length(indecP);
    indec:=[]; 
    deg:=[0..2*n-1];


    for i in [1..n] do
        Add(indec,indecP[n-i+1]);
    od;

    for i in [1..n] do
        Add(indec,indecI[n-i+1]);
    od;

    return rec(indec:=indec, deg:=deg);
end;


#A3 case:

construct_L:= function(M, tuple)
    local L, f, V2, V3, gens, B, j;
    V2:= [6,5,7];
    V3:= [9,10,8];
    gens:= [];
    B:= BasisVectors(Basis(M));
    
    Add(gens, B[tuple[1][1]]);
    
    for j in [1..2] do
        Add( gens, B[ V2[ tuple[2][j] ] ] );
        Add( gens, B[ V3[ tuple[3][j] ] ] );
    od;
    

    L:= SubRepresentation(M, gens);
    f:= SubRepresentationInclusion(M, gens);
    return rec(L:=L, f:=f);
end;




hom_pos_dim:= function(L, MmodL, tuple)
    local dim, H, M, deg, l, P, index1, index2, flatM, k, i, j;
    dim:=0;
    H:= HomOverAlgebra(L, MmodL);
    deg:= [ [3,4,5,6], [3,2,5], [3,4,1] ];
    
    for i in [1..Length(H)] do
        M:= MatricesOfPathAlgebraMatModuleHomomorphism(H[i]);
        l:= StructuralCopy(deg);
        P:= [];

        Add(P, [ Remove(l[1], tuple[1][1]) ] );
        
        Add(P, [ Remove(l[2], tuple[2][2]) ] );
        Add(P[2], Remove(l[2], tuple[2][1]),1 );

        Add(P, [ Remove(l[3], tuple[3][2]) ] );
        Add(P[3], Remove(l[3], tuple[3][1] ),1 );
        Sort(P[2]);
        Sort(P[3]);
        index1:= fail;  index2:= fail;
        for k in [1..Length(M)] do
            flatM := Flat(M[k]);
            for j in [1..Length(flatM)] do
            if flatM[j] <> 0 then
                index1 := k;
                index2 := j;
                break;
            fi;
            od;
            if index1 <> fail then break; fi;
        od;

        if index1 = 1 then
            if P[1][1] < l[1][index2] then
                dim:= dim +1;
            fi;
        else 
            if P[index1][index2] < l[index1][1] then
                dim:= dim +1;
            fi;
        fi;
    od;
    return dim;
end;



A3dimensions:= function(A, tuples)
    local dim, L, MmodL, indec, M, deg, O, H, i, f;
    dim:=[];
    O:=AssignDegree(A);
    indec:= O.indec;

    M:=DirectSumOfQPAModules(indec);

        for i in [1..Length(tuples)] do
            O:= construct_L(M, tuples[i]);
            L:= O.L;
            f:= O.f;
            MmodL:= CoKernel(f);
            Add(dim, hom_pos_dim(L, MmodL, tuples[i]));
        od;
    return dim;
end;



#D4 case:


D4construct_L:= function(M, tuple)
    local L, f, V, gens, B, j;
    V:= [[1,5,2,3,4],[7,6,8,9,10],[13,12,11,14],[17,16,18,15]];
    gens:= [];
    B:= BasisVectors(Basis(M));
    
    Add(gens, B[V[1][ tuple[1][1] ]]);
    
    Add(gens, B[V[2][ tuple[2][1] ]]);
    Add(gens, B[V[2][ tuple[2][2] ]]);

    for j in [1..3] do
        Add( gens, B[ V[3][ tuple[3][j] ] ] );
        Add( gens, B[ V[4][ tuple[4][j] ] ] );
    od;
    

    L:= SubRepresentation(M, gens);
    f:= SubRepresentationInclusion(M, gens);
    return rec(L:=L, f:=f);
end;




D4hom_pos_dim:= function(L, MmodL, tuple)
    local dim, H, M, deg, l, P, index1, index2, flatM, k, i, j;
    dim:=0;
    H:= HomOverAlgebra(L, MmodL);
    deg:= [ [4,8,5,6,7], [4,3,5,6,7], [4,3,2,6], [4,3,5,1] ];
    
    for i in [1..Length(H)] do
        M:= MatricesOfPathAlgebraMatModuleHomomorphism(H[i]);
        l:= StructuralCopy(deg);
        P:= [];

        Add(P, [ Remove(l[1], tuple[1][1]) ] );
        
        Add(P, [ Remove(l[2], tuple[2][2]) ] );
        Add(P[2], Remove(l[2], tuple[2][1]),1 );

        Add(P, [ Remove(l[3], tuple[3][3]) ] );
        Add(P[3], Remove(l[3], tuple[3][2] ),1 );
        Add(P[3], Remove(l[3], tuple[3][1] ),1 );

        Add(P, [ Remove(l[4], tuple[4][3]) ] );
        Add(P[4], Remove(l[4], tuple[4][2]),1 );
        Add(P[4], Remove(l[4], tuple[4][1] ),1 );

        Sort(l[1]);
        Sort(l[2]);
        
        Sort(P[2]);
        Sort(P[3]);
        Sort(P[4]);
        index1:= fail;  index2:= fail;
        for k in [1..Length(M)] do
            flatM := Flat(M[k]);
            for j in [1..Length(flatM)] do
            if flatM[j] <> 0 then
                index1 := k;
                index2 := j;
                break;
            fi;
            od;
            if index1 <> fail then break; fi;
        od;

        if index1 = 1 then
            if P[1][1] < l[1][index2] then
                dim:= dim +1;
            fi;
        elif index1 = 2 then
            if index2 < 4 then
                if P[2][1] < l[2][index2] then
                    dim:= dim +1;
                fi;
            else 
                if P[2][2] < l[2][index2-3] then
                    dim:= dim +1;
                fi;
            fi;
        else  
            if P[index1][index2] < l[index1][1] then
                dim:= dim +1;
            fi;
        fi;
    od;
    return dim;
end;



D4dimensions:= function(A, tuples)
    local dim, L, MmodL, indec, M, deg, O, H, i, f;
    dim:=[];
    O:=AssignDegree(A);
    indec:= O.indec;

    M:=DirectSumOfQPAModules(indec);

        for i in [1..Length(tuples)] do
            O:= D4construct_L(M, tuples[i]);
            L:= O.L;
            f:= O.f;
            MmodL:= CoKernel(f);
            Add(dim, D4hom_pos_dim(L, MmodL, tuples[i]));
        od;
    return dim;
end;






#D5


D5construct_L:= function(M, tuple)
    local L, f, V, gens, B, j;
    V:= [[1,6,5,2,3,4],[8,7,12,9,10,11],[15,14,13,16,17,18],[22,21,20,19,23],[27,26,25,28,24]];
    gens:= [];
    B:= BasisVectors(Basis(M));
    
    Add(gens, B[V[1][ tuple[1][1] ]]);
    
    Add(gens, B[V[2][ tuple[2][1] ]]);
    Add(gens, B[V[2][ tuple[2][2] ]]);

    Add(gens, B[V[3][ tuple[3][1] ]]);
    Add(gens, B[V[3][ tuple[3][2] ]]);
    Add(gens, B[V[3][ tuple[3][3] ]]);

    for j in [1..4] do
        Add( gens, B[ V[4][ tuple[4][j] ] ] );
        Add( gens, B[ V[5][ tuple[5][j] ] ] );
    od;
    

    L:= SubRepresentation(M, gens);
    f:= SubRepresentationInclusion(M, gens);
    return rec(L:=L, f:=f);
end;


D5hom_pos_dim:= function(L, MmodL, tuple)
    local dim, H, M, deg, l, P, index1, index2, flatM, k, i, j;
    dim:=0;
    H:= HomOverAlgebra(L, MmodL);
    deg:= [ [5,10,9,6,7,8], [5,4,9,6,7,8], [5,4,3,6,7,8], [5,4,3,2,7], [5,4,3,6,1] ];
    
    for i in [1..Length(H)] do
        M:= MatricesOfPathAlgebraMatModuleHomomorphism(H[i]);
        l:= StructuralCopy(deg);
        P:= [];

        Add(P, [ Remove(l[1], tuple[1][1]) ] );
        
        Add(P, [ Remove(l[2], tuple[2][2]) ] );
        Add(P[2], Remove(l[2], tuple[2][1]),1 );

        Add(P, [ Remove(l[3], tuple[3][3]) ] );
        Add(P[3], Remove(l[3], tuple[3][2] ),1 );
        Add(P[3], Remove(l[3], tuple[3][1] ),1 );

        Add(P, [ Remove(l[4], tuple[4][4]) ] );
        Add(P[4], Remove(l[4], tuple[4][3]),1 );
        Add(P[4], Remove(l[4], tuple[4][2] ),1 );
        Add(P[4], Remove(l[4], tuple[4][1] ),1 );

        Add(P, [ Remove(l[5], tuple[5][4]) ] );
        Add(P[5], Remove(l[5], tuple[5][3]),1 );
        Add(P[5], Remove(l[5], tuple[5][2] ),1 );
        Add(P[5], Remove(l[5], tuple[5][1] ),1 );

        Sort(l[1]);
        Sort(l[2]);
        Sort(l[3]);
        
        Sort(P[2]);
        Sort(P[3]);
        Sort(P[4]);
        Sort(P[5]);

        index1:= fail;  index2:= fail;
        for k in [1..Length(M)] do
            flatM := Flat(M[k]);
            for j in [1..Length(flatM)] do
            if flatM[j] <> 0 then
                index1 := k;
                index2 := j;
                break;
            fi;
            od;
            if index1 <> fail then break; fi;
        od;

        if index1 = 1 then
            if P[1][1] < l[1][index2] then
                dim:= dim +1;
            fi;
        elif index1 = 2 then
            if index2 < 5 then
                if P[2][1] < l[2][index2] then
                    dim:= dim +1;
                fi;
            else 
                if P[2][2] < l[2][index2-4] then
                    dim:= dim +1;
                fi;
            fi;
        elif index1 = 3 then
            if index2 < 4 then
                if P[3][1] < l[3][index2] then
                    dim:= dim +1;
                fi;
            elif index2 < 7 then
                if P[3][2] < l[3][index2-3] then
                    dim:= dim +1;
                fi;
            else 
                if P[3][3] < l[3][index2-6] then
                    dim:= dim +1;
                fi;
            fi;
        else  
            if P[index1][index2] < l[index1][1] then
                dim:= dim +1;
            fi;
        fi;
    od;
    return dim;
end;


D5dimensions:= function(A, tuples)
    local dim, L, MmodL, indec, M, deg, O, H, f, i;
    dim:=[];
    O:=AssignDegree(A);
    indec:= O.indec;

    M:=DirectSumOfQPAModules(indec);

        for i in [1..Length(tuples)] do
            O:= D5construct_L(M, tuples[i]);
            L:= O.L;
            f:= O.f;
            MmodL:= CoKernel(f);
            Add(dim, D5hom_pos_dim(L, MmodL, tuples[i]));
        od;
    return dim;
end;




#D6



D6construct_L:= function(M, tuple)
    local L, f, V, gens, B, j;
    V:= [[1,7,6,5,2,3,4],[9,8,14,13,10,11,12],[17,16,15,21,18,19,20],[25,24,23,22,26,27,28],[33,32,31,30,29,34],[39,38,37,36,40,35]];
    gens:= [];
    B:= BasisVectors(Basis(M));
    
    Add(gens, B[V[1][ tuple[1][1] ]]);
    
    Add(gens, B[V[2][ tuple[2][1] ]]);
    Add(gens, B[V[2][ tuple[2][2] ]]);

    Add(gens, B[V[3][ tuple[3][1] ]]);
    Add(gens, B[V[3][ tuple[3][2] ]]);
    Add(gens, B[V[3][ tuple[3][3] ]]);

    for j in [1..4] do
        Add( gens, B[ V[4][ tuple[4][j] ] ] );
    od;


    for j in [1..5] do
        Add( gens, B[ V[5][ tuple[5][j] ] ] );
        Add( gens, B[ V[6][ tuple[6][j] ] ] );
    od;
    

    L:= SubRepresentation(M, gens);
    f:= SubRepresentationInclusion(M, gens);
    return rec(L:=L, f:=f);
end;


D6hom_pos_dim:= function(L, MmodL, tuple)
    local dim, H, M, deg, l, P, index1, index2, flatM, k, i, j;
    dim:=0;
    H:= HomOverAlgebra(L, MmodL);
    deg:= [ [6,12,11,10,7,8,9], [6,5,11,10,7,8,9], [6,5,4,10,7,8,9], [6,5,4,3,7,8,9], [6,5,4,3,2,8],[6,5,4,3,7,1] ];
    
    for i in [1..Length(H)] do
        M:= MatricesOfPathAlgebraMatModuleHomomorphism(H[i]);
        l:= StructuralCopy(deg);
        P:= [];

        Add(P, [ Remove(l[1], tuple[1][1]) ] );
        
        Add(P, [ Remove(l[2], tuple[2][2]) ] );
        Add(P[2], Remove(l[2], tuple[2][1]),1 );

        Add(P, [ Remove(l[3], tuple[3][3]) ] );
        Add(P[3], Remove(l[3], tuple[3][2] ),1 );
        Add(P[3], Remove(l[3], tuple[3][1] ),1 );

        Add(P, [ Remove(l[4], tuple[4][4]) ] );
        Add(P[4], Remove(l[4], tuple[4][3]),1 );
        Add(P[4], Remove(l[4], tuple[4][2] ),1 );
        Add(P[4], Remove(l[4], tuple[4][1] ),1 );

        Add(P, [ Remove(l[5], tuple[5][5]) ] );
        Add(P[5], Remove(l[5], tuple[5][4]),1 );
        Add(P[5], Remove(l[5], tuple[5][3] ),1 );
        Add(P[5], Remove(l[5], tuple[5][2] ),1 );
        Add(P[5], Remove(l[5], tuple[5][1] ),1 );

        Add(P, [ Remove(l[6], tuple[6][5]) ] );
        Add(P[6], Remove(l[6], tuple[6][4]),1 );
        Add(P[6], Remove(l[6], tuple[6][3] ),1 );
        Add(P[6], Remove(l[6], tuple[6][2] ),1 );
        Add(P[6], Remove(l[6], tuple[6][1] ),1 );

        Sort(l[1]);
        Sort(l[2]);
        Sort(l[3]);
        Sort(l[4]);
        

        Sort(P[2]);
        Sort(P[3]);
        Sort(P[4]);
        Sort(P[5]);
        Sort(P[6]);

        index1:= fail;  index2:= fail;
        for k in [1..Length(M)] do
            flatM := Flat(M[k]);
            for j in [1..Length(flatM)] do
            if flatM[j] <> 0 then
                index1 := k;
                index2 := j;
                break;
            fi;
            od;
            if index1 <> fail then break; fi;
        od;

        if index1 = 1 then
            if P[1][1] < l[1][index2] then
                dim:= dim +1;
            fi;

        elif index1 = 2 then
            if index2 < 6 then
                if P[2][1] < l[2][index2] then
                    dim:= dim +1;
                fi;
            else 
                if P[2][2] < l[2][index2-5] then
                    dim:= dim +1;
                fi;
            fi;
            
        elif index1 = 3 then
            if index2 < 5 then
                if P[3][1] < l[3][index2] then
                    dim:= dim +1;
                fi;
            elif index2 < 9 then
                if P[3][2] < l[3][index2-4] then
                    dim:= dim +1;
                fi;
            else 
                if P[3][3] < l[3][index2-8] then
                    dim:= dim +1;
                fi;
            fi;

        elif index1 = 4 then
            if index2 < 4 then
                if P[4][1] < l[4][index2] then
                    dim:= dim +1;
                fi;
            elif index2 < 7 then
                if P[4][2] < l[4][index2-3] then
                    dim:= dim +1;
                fi;
            elif index2 < 10 then
                if P[4][3] < l[4][index2-6] then
                    dim:= dim +1;
                fi;
            else 
                if P[4][4] < l[4][index2-9] then
                    dim:= dim +1;
                fi;
            fi;

        else  
            if P[index1][index2] < l[index1][1] then
                dim:= dim +1;
            fi;
        fi;
    od;
    return dim;
end;


D6dimensions:= function(A, tuples)
    local dim, L, MmodL, indec, M, deg, O, H, f, i;
    dim:=[];
    O:=AssignDegree(A);
    indec:= O.indec;

    M:=DirectSumOfQPAModules(indec);

        for i in [1..Length(tuples)] do
            O:= D6construct_L(M, tuples[i]);
            L:= O.L;
            f:= O.f;
            MmodL:= CoKernel(f);
            Add(dim, D6hom_pos_dim(L, MmodL, tuples[i]));
        od;
    return dim;
end;



#Method for analyzing


Findi:= function(d,i)
    local pos, j;
    pos:=[];
    for j in [1..Length(d)] do
        if d[j] = i then
            Add(pos, j);
        fi;
    od;
    return pos;
end;
