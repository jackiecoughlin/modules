functor PQSortFn(structure Q: PQUEUE) :> SORT where type elem = Q.elem =
  struct 
    type elem = Q.elem 
    val compare = Q.compare_elem 
    
    (* extractall pq extracts all elements of priority queue pq in
       ascending order, returning them as a list *)
    fun extractAll pq =                  
          if Q.isEmpty pq then []
          else 
            let val (minElem, newPQ) = Q.deletemin pq
            in  minElem :: extractAll newPQ 
            end 

    (* sort xs returns the list xs sorted in increasing order *)
    fun sort xs =        
          let val pq = List.foldr (fn (x, ys) => Q.insert (x, ys)) Q.empty xs 
          in extractAll pq 
          end 

  end 