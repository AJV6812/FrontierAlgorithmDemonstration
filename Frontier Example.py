import math


# A tool to print out letters assigned to each vertex instead of numbers
def translate(obj):
    if type(obj) == type(set()):
        return [translate(x) for x in list(obj)]
    elif type(obj) == type(0):
        return chr(ord("a") + obj)
    elif type(obj) == type(""):
        return obj
    elif type(obj) == type([]):
        return [translate(x) for x in list(obj)]
    else:
        raise NotImplementedError

# Finds all edges where the edge starts from an element inside the provided vertex set
def get_edges_from_set(v_set):
    out = []
    for vertex in v_set:
        out = out + [(vertex,x) for x,y in enumerate(edges[vertex]) if y != -1]

    return out

# Given a directed forest and a node, recursively count the size of the forest.
def count_size(forest, root):
    return 1 + sum([count_size(forest, destination) for origin, destination in forest if origin == root])

# This is the custom queue data structure used by the algorithm. It's not implemented in the way that gives the optimal run time, but it works the same as the actual structure for demonstration purposes.
class CustomQueue():
    def __init__(self, layer_limit, bound):
        self.layer_limit = layer_limit
        self.bound = bound
        self.dict = dict()


    def insert(self, key, value):
        self.dict[key] = value

    def batch_prepend(self, lis):
        for elem in lis:
            self.insert(elem[0], elem[1])

    # Keep pulling the smallest edge until we reach the layer limit. Then return the smallest thing left so the algorithm knows where to put the next boundary.
    def pull(self):
        out = set()

        while len(self.dict) != 0 and len(out) < self.layer_limit:
            mini = min(self.dict.keys(), key=lambda x: self.dict[x])
            self.dict.pop(mini)
            out.add(mini)
        return min(self.dict.values()) if len(self.dict) != 0 else self.bound, out

    def size(self):
        return len(self.dict)
    

# Function from the paper that prunes our source set to only include pivotal vertices
def FindPivots(bound, source_set):
    working_set = set(source_set)
    working_sets = [set(source_set)]

    # Go through k hops
    for i in range(1, k+1):
        working_sets.append(set())
        for origin, destination in get_edges_from_set(working_sets[i-1]):
            if d[origin] + edges[origin][destination] <= d[destination]:
                d[destination] = d[origin] + edges[origin][destination]
                if d[origin] + edges[origin][destination] < bound:
                    working_sets[i] = working_sets[i].union({destination})

        working_set = working_set.union(working_sets[i])

        # If set is too large, regress ot the previous layer until it becomes more manageable (this happens rarely on sparse graphs)
        if len(working_set) > k * len(source_set):
            return set(source_set), working_set

    forest = [(origin, destination) for origin, destination in get_edges_from_set(working_set) if destination in working_set and d[origin] + edges[origin][destination] == d[destination]]

    roots = [x for x,y in forest if x not in [z for w,z in forest]]

    # If our source vertex cannot reach more than k vertices, this vertex is basically in a 'dead-end' from an SSSP perspective, so we can remove it as a pivot for the next iteration
    pivots = [root for root in roots if count_size(forest, root) >= k]

    return pivots, working_set

# This case will run when our source_set of size 1. It runs something very similar to Dijkstra.
def BaseCase(bound, source_set):
    assert len(source_set) == 1

    source_elem = list(source_set)[0]

    explored = set(source_set)

    H = {source_elem: d[source_elem]}

    while len(H) != 0 and len(explored) < k+1:
        origin = min(H.items(), key=lambda x: x[1])[0]
        H.pop(origin)

        explored.add(origin)

        for temp, destination in get_edges_from_set({origin}):
            if d[origin] + edges[origin][destination] <= d[destination] and d[origin] + edges[origin][destination] < bound:
                d[destination] = d[origin] + edges[origin][destination]

                H[destination] = min(H.get(destination, float('inf')), d[destination])


    if len(explored) <= k:
        return bound, explored
    else:
        next_bound = max([d[x] for x in explored])
        return next_bound, {x for x in explored if d[x] < next_bound}

# This is our BMSSP solver. It takes a level, a maximum bound and a source set as inputs to solve the problem.
def BMSSP(level, bound, source_set):
    if level==0:
        return BaseCase(bound, source_set)

    pivots, working_set = FindPivots(bound,source_set)

    D = CustomQueue(2**((level-1)*t), bound)


    for pivot in pivots:
        D.insert(pivot, d[pivot])

    i=0
    next_bounds=[]
    bounds = [0]
    source_sets = [set()]
    explored_layers = [set()]
    if len(pivots) == 0:
        next_bounds.append(bound)
    else:
        next_bounds.append(min(pivots, key=lambda x: d[x]))

    explored = set()

    while len(explored) < k * 2**(level * t) and D.size() != 0:
        i+=1
        b,s = D.pull()
        bounds.append(b)
        source_sets.append(s)

        b,u = BMSSP(level-1, bounds[i], source_sets[i])
        explored_layers.append(u)
        next_bounds.append(b)
        
        explored = explored.union(explored_layers[i])

        K = set()

        for origin, destination in get_edges_from_set(explored_layers[i]):
            if d[origin] + edges[origin][destination] <= d[destination]:
                d[destination] = d[origin] + edges[origin][destination]
                if bounds[i] <= d[destination] < bound:
                    D.insert(destination, d[destination])
                elif next_bounds[i] <= d[destination] < bounds[i]:
                    K.add((destination, d[destination]))

        D.batch_prepend(K.union({(x,d[x]) for x in source_sets[i] if next_bounds[i] <= d[x] < bounds[i]}))

    return min(next_bounds[i], bound), explored.union({x for x in working_set if d[x] < min(next_bounds[i], bound)})
    

# This is the graph reader. Simply type a comma spaced array with -1 for no edge otherwise the number corresponds to the weight of that edge.
with open("graph.txt", "r") as f:
    edges = [[int(y) for y in x.split(",")] for x in f.read().strip().split("\n")]

# Our global distance array. The source vertex has distance 0
d = [float('inf') for vertex in edges]
d[0] = 0

#k,t values as defined by the paper
k = math.floor(math.log(len(edges),2)**(1/3))
t = math.floor(math.log(len(edges),2)**(2/3))

# Starting level as defined by the paper. We want an infinite starting bound and a source set of only the source which is the 0 vertex.
BMSSP(math.ceil(math.log(len(edges), 2)/t), float('inf'), {0})

# Print output
print(d)
