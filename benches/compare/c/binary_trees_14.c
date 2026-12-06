// Reference C implementation of binary_trees_14 (malloc/free per node, gcc -O3)
#include <assert.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct Node {
    struct Node *left;
    struct Node *right;
} Node;

static Node *make_tree(int depth) {
    Node *n = (Node *)malloc(sizeof(Node));
    if (depth <= 0) {
        n->left = NULL;
        n->right = NULL;
    } else {
        n->left = make_tree(depth - 1);
        n->right = make_tree(depth - 1);
    }
    return n;
}

static int64_t check_tree(const Node *n) {
    if (n->left == NULL) return 1;
    return 1 + check_tree(n->left) + check_tree(n->right);
}

static void free_tree(Node *n) {
    if (n->left != NULL) {
        free_tree(n->left);
        free_tree(n->right);
    }
    free(n);
}

int main(void) {
    const int min_depth = 4;
    const int max_depth = 14;
    const int stretch_depth = max_depth + 1;

    Node *stretch = make_tree(stretch_depth);
    assert(check_tree(stretch) == 65535);
    free_tree(stretch);

    Node *long_lived = make_tree(max_depth);

    int64_t total_checks = 0;
    for (int depth = min_depth; depth <= max_depth; depth += 2) {
        int iterations = 1 << (max_depth - depth + min_depth);
        int64_t sum = 0;
        for (int i = 0; i < iterations; i++) {
            Node *t = make_tree(depth);
            sum += check_tree(t);
            free_tree(t);
        }
        total_checks += sum;
    }

    assert(check_tree(long_lived) == 32767);
    free_tree(long_lived);
    assert(total_checks > 0);
    return 0;
}
